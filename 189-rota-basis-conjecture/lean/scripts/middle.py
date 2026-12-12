"""Supply proposed rule arguments for the size-three and size-four repair clauses."""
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

def run(name):
    isolated=name.startswith('isolated')
    dimension=3 if name.endswith('three') else 4
    cert=''.join(w.title() for w in name.split('-'))
    tier=cert if isolated else cert[6:]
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
        if line==1179:
            arg=d["cols"]
        if line==1189:
            arg=(*[x for x in d['cols'] if x!=d['y']],d['y'],d.get('rank4',1))
        if line==1227:
            arg=(d['y'],d['b'],next(x for x in d['cols'] if x not in (d['b'],d['y'])),d['z'],index(d['x']),d['i'])
        if line==82:
            arg=(f.f_back.f_locals["p"],d["original"],d["image"])
        info.append((line,cl,arg))
    r.Formula.add=record
    try:
        g=make(name)
    finally:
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
    base='''import Rota.Repair.Rules
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/- Gate meanings for repair-five.z. The indices of omitted true
   premises are interpreted via the marked independent sets. -/
namespace Rota.Fifteen.Repair.Five
'''
    for n,terms in gates.items():
        base+=f'def g{n} (I : Test) : Prop  := '+ ' ∨ '.join(map(show,terms))+'\n'
    def aux(lo,hi):
        nonlocal base
        if hi-lo<=48:
            base+=f'def a{lo} (I : Test) (i : Nat) : Prop := {enum_aux(lo,hi)}\n'
            return f'a{lo} I i'
        m=(lo+hi)//2
        return f'(if i < {m} then {aux(lo,m)} else {aux(m,hi)})'
    tree=aux(min(gates),max(gates)+1)
    base+=f'def aux (I : Test) (i : Nat) : Prop := {tree}\n'
    out=[]
    extra=[]
    def encode(xs):
        return sum((g.local_atoms[s] if g.local_atoms[s]!=1 else 0)<<(13*i) for i,s in enumerate(xs))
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
        elif l==1179:
            rule=[3,*map(var,arg)]
        elif l==1189:
            a,b,y,r4=arg
            tests=[a,b]+[sum(z) for z in reversed(list(combinations(r.bits(y),dimension)))]
            if dimension==4 or r4==1:
                witness=0 if dimension==4 else next(y^x for x in r.bits(y) if var(y^x)>=8192)
                rule=[9,encode(tests),a,b,y,witness]
            else:
                assert len(gates[r4])==5
                rule=[10,encode(tests),a,b,y,r4,*gates[r4]]
        elif l==1227:
            y,b,c,z,x,i=arg
            need=[b,c]+[y^u for u in r.bits(z)]+[(z^(1<<x))|u for u in r.bits(b)]
            avoid=[z]+[(y^(1<<x))|u for u in r.bits(b) if index(u)%5!=i]
            rule=[11,*arg,encode(need),encode(avoid)]
        elif l==82:
            p,orig,image=arg
            code=sum(x<<(3*i) for i,x in enumerate(p))
            chain=[]
            same=1
            for a,b in zip(orig,image):
                if a==b:
                    chain.extend((0,0,0))
                    continue
                if (-same,-a,b)==cl: break
                i=g.gates[-b,a]
                if same==1:
                    chain.extend((1,i,0))
                    same=i
                else:
                    k=g.gates[tuple(sorted((-same,-i)))]
                    chain.extend((2 if -same < -i else 3,i,k))
                    same=-k
            else: raise ValueError(cl)
            rule=[8,code,*orig,*image,*chain]
        elif l in [68,69]:
            v=cl[-1] if l==68 else -cl[0]
            if len(gates[v])==5:
                assert min(gates[v])>1
                rule=[12,v,*gates[v],-cl[0]] if l==68 else [13,v,*gates[v]]
            else:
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
    base+='\ndef Special (I : Test) :=\n  '+' ∧\n  '.join(f'e{i} I' for i in range(len(extra)))+'\n\nend Rota.Fifteen.Repair.Five\n'
    Path(f'Rota/Repair/{tier}Gates.lean').write_text(base.replace('repair-five.z',name+'.z').replace('Rota.Fifteen.Repair.Five','Rota.Fifteen.Repair.'+tier))
    Path(f'Rota/Repair/{tier}Rules.lean').write_text(f"""import Rota.Certificates.{cert}
import Rota.Repair.MiddleImporter
import Rota.Repair.{tier}Gates

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
justifyMiddle {cert} {tier} {dimension} {int(isolated)} 0x{key:x} {len(extra)} "{';'.join(out)}"
""")
    print(cert,len(out))
if __name__=='__main__':
    for name in ['isolated-three','isolated-four','repair-three','repair-four']:
        run(name)
