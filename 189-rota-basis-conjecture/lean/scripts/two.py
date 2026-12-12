"""Supply proposed rule arguments for the two-defect input clauses."""
from translate import make, r, src
from pathlib import Path
from itertools import combinations
from inspect import currentframe
import zlib

def tag(x):
    return 2*abs(x) + int(x < 0)

def index(x):
    assert x.bit_count()==1
    return x.bit_length()-1

def main():
    name='two-defects'
    original=r.Formula.add
    info=[None,None]
    def record(self,*cl):
        n=len(self.clauses)
        original(self,*cl)
        if n==len(self.clauses): return
        f=currentframe().f_back
        d=f.f_locals
        line=f.f_lineno
        arg=()
        if line==1161:
            arg=(d['a'],index(d['x']),index(d['y']),index(d['z']))
        if line==1167:
            arg=(sum(sum(x) for x in d['parts']),d['t'],*[index(x//1057) for x in d['rows']])
        if line==1296:
            arg=(d['y'],index(d['x']))
        info.append((line,cl,arg))
    r.Formula.add=record
    g=make(name)
    r.Formula.add=original
    assert len(info)==len(g.clauses)+1
    ids=set()
    for line in zlib.decompress((src/'proofs_r2'/f'{name}.z').read_bytes()).splitlines():
        terms=list(map(int,line.split()))
        ids.update(x for x in terms[terms.index(0)+1:] if x<=len(g.clauses))
    key=sum(s<<(15*v) for s,v in g.local_atoms.items() if v>1)
    masks={v:s for s,v in g.local_atoms.items() if v>1}
    gates={v:p for p,v in g.gates.items()}
    def var(s):
        return g.local_atoms[s] if g.local_atoms[s]>1 else 8192+s
    def show(x):
        return ('¬ ' if x<0 else '')+(f'I {masks[abs(x)]}' if abs(x) in masks else f'g{abs(x)} I')
    def enum_aux(lo,hi):
        if hi-lo==1: return f'g{lo} I'
        m=(lo+hi)//2
        return f'(if i < {m} then {enum_aux(lo,m)} else {enum_aux(m,hi)})'
    base='''import Rota.Fifteen

/- Gate meanings for two-defects.z. The indices of omitted true
   premises are interpreted via the marked independent sets. -/
namespace Rota.Fifteen.Two
'''
    for n,(x,y) in gates.items():
        base+=f'def g{n} (I : Test) : Prop := {show(x)} ∨ {show(y)}\n'
    base+=f'\ndef aux (I : Test) (i : Nat) : Prop := {enum_aux(min(gates),max(gates)+1)}\n'
    out=[]
    extra=[]
    for cid in sorted(ids):
        l,cl,arg=info[cid]
        if l==1156: rule=[0,-cl[0],cl[1]]
        elif l==1161:
            s,x,y,z=arg
            rule=[1,var(s|1<<x|1<<y),var(s|1<<z),cl[2],cl[3],*arg]
        elif l==1167:
            s,t,*_=arg
            ordered=list(reversed(list(combinations(r.bits(s),t+1))))
            lookup=sum(var(sum(m))<<(13*i) for i,m in enumerate(ordered))
            rule=[2,lookup,*arg]
        elif l==1296:
            u,x=arg
            # The other two columns have no zero positions, even at a forced entry.
            a,b=cl[:2]
            if -1 in (a,b):
                aa,bb=next([p for p in cols if p!=u] for cols in r.PARTITIONS
                    if u in cols and tuple(-g.local_atoms[p] for p in cols if p!=u)==(a,b))
                a,b=-var(aa),-var(bb)
            rule=[3,-a,-b,var(u^(1<<x)),u,x]
        elif l in [68,69]:
            v=cl[-1] if l==68 else -cl[0]
            a,b=gates[v]
            rule=[6 if l==69 else 4 if cl[0]==-a else 5,v,tag(a),tag(b)]
        else:
            c=g.clauses[cid-1]
            rule=[7,len(extra),*map(tag,c)]
            print(len(extra),l,c,' ∨ '.join(map(show,c)))
            extra.append(' ∨ '.join(map(show,c))+' ∨ False')
        out.append(' '.join(map(str,rule)))
    base+='\n'
    for i,x in enumerate(extra):
        base+=f'def e{i} (I : Test) : Prop := {x}\n'
    base+='\ndef Special (I : Test) :=\n  '+' ∧\n  '.join(f'e{i} I' for i in range(len(extra)))+'\n\nend Rota.Fifteen.Two\n'
    Path('Rota/TwoGates.lean').write_text(base)
    Path('Rota/TwoRules.lean').write_text(f'''import Rota.Certificates.TwoDefects
import Rota.TwoImporter

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
justifyTwo 0x{key:x} {len(extra)} "{';'.join(out)}"
''')
    print(len(out))
if __name__=='__main__': main()
