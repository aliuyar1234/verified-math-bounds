"""Transcribe the scalar part of the Track 175 witness into signed monomials.

Run with the path to record.json. The Python translation is outside the proof.
Any integer lists it emits have their own zero value and tail checked in Lean.
"""
from pathlib import Path
import sys,json,collections,math,hashlib
from fractions import Fraction as F
data=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(data).hexdigest() == "7eb5fea24aa9d011316a80be6042d9242eff58a803b859dba8fe5a98a7434abb"
o=json.loads(data)
assert not any(o['z']) and not o['lower'] and 'wave' not in o and 'exchange' not in o
out = Path(__file__).resolve().parents[1]/'Track175'/'Data'
out.mkdir(exist_ok=True)
R=o['radii']+[1000]; n=len(R)-1; B=o['B']; D=o['den']; V=o['V']; K=1241*D//10000-B[n][n]
C=collections.Counter({1000:o['lam']})
for i in range(n): C[R[i]]-=2*B[i][n]+o['G'][i]
cutoff,(bg,)=o['background']
K-=math.ceil(2*sum(bg[:n+1])+F(10**6*bg[-1],cutoff)-bg[-1])
for i,r in enumerate(R[:n]): C[r]+=2*bg[i]
for a,b,c,d,w in o['upper']: C[d]-=w
for m,rs,ds,w in o['cuts']:
 if m==1: C[rs[0]]-=w
 elif m==2:
  K-=w
  for r in rs: C[r]+=w
 else:
  assert m==3
  K-=w
  C[rs[0]]+=w
  C[ds[0]]+=w; C[ds[1]]+=w; C[ds[2]]-=w
for m,d,w in o['linear']:
 if m==1:C[d]-=w
 else: K-=w; C[d]+=2*w; C[2*d]-=w
even,odd=o['tailV']
for i,r in enumerate(R):
 for j,s in enumerate(R):
  C[abs(r-s)]-=(even[i][j]+odd[i][j])//2
  C[r+s]-=(even[i][j]-odd[i][j])//2
  for l,M in enumerate(V): M[i][j]-=o['tailV'][l%2][i][j]
K+=C.pop(0)
assert K==48250630394
origin=K+o['cosine']+sum(C.values())-sum(map(sum,V[0]))
assert origin==10**12+10479265

def entry(tag, args, c, numer, denom, z=0, e=0, odd=0):
    return (f"(.{tag} {' '.join(map(str,args))}, {c})",
            (c*z, c*e, c*odd, abs(c)*numer//denom+1))

blocks = []
scalars = [entry('scalar',[d],c,1,17*d,1) for d,c in sorted(C.items()) if c]
blocks += [scalars[:170],scalars[170:]]
for l,M in enumerate(V):
    q = o['deriv'][l]
    assert all(M[i][j]==M[j][i] for i in range(len(R)) for j in range(len(R)))
    w=-(2*l+1)
    delta=2+l*(l+1)
    block=[]
    for i,r in enumerate(R):
        for j,s in enumerate(R[:i+1]):
            c=w*M[i][j]*(1 if i==j else 2)
            if c:
                block.append(entry('pair',[l,r,s],c,1,225*r*s,int(l==0)))
        if q[i]:
            block.append(entry('mixed',[l,r],2*w*q[i],24000+delta,15*r*24000))
    block.append(entry('square',[l],w*q[-1],delta*(48000+delta),24000**2,
                       e=int(l%2==0),odd=l%2))
    blocks.append(block)

def total(rows):
    return tuple(map(sum,zip(*(v for _,v in rows))))

def args(rows):
    return " ".join(f"({a})" if a<0 else str(a) for a in total(rows))

header="""module

public import Track175.Accounting

@[expose] public section

noncomputable section
namespace Track175.Record.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

"""
names=[]
for start in range(0,len(blocks),10):
    group=blocks[start:start+10]
    name=f'Bank{start//10:02d}'
    names.append(name)
    lines=[header]
    ids=[]
    for j,rows in enumerate(group,start):
        i=f'b{j:03d}'
        ids.append(i)
        lines.append(f"def {i}Terms : List Term := [\n  "+",\n  ".join(a for a,_ in rows)+"]\n")
        lines.append(f"def {i} : Block := block {i}Terms {args(rows)} (by decide +kernel)\n")
    lines.append(f'def {name} : Block := combineAll [' + ', '.join(ids) + ']\n')
    lines.append('end Track175.Record.Data\n')
    (out/f'{name}.lean').write_text('\n'.join(lines))
rows=sum(blocks,[])
z,e,q,cost=total(rows)
print('blocks, terms, origin contribution, even, odd, total cost:', len(blocks),len(rows),z,e,q,cost)
assert K+o['cosine']+z==origin and cost<2207000000
s='module\n\n'+''.join(f'public import Track175.Data.{a}\n' for a in names)
s+='\n@[expose] public section\n\nnoncomputable section\nnamespace Track175.Record\n\n'
s+='def assembled : Block := combineAll [\n  '+',\n  '.join('Data.'+a for a in names)+']\n\n'
s+=f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem assembled_totals :
    assembled.s = ⟨true, {z}, {e}, {q}, {cost}⟩ := by decide +kernel

end Track175.Record
'''
(out/'All.lean').write_text(s)
