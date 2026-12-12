"""Supply arguments for the nine two-row proofs. All proposed steps are kernel checked."""
import sys,zlib
from inspect import currentframe
from itertools import combinations
from pathlib import Path
from translate import r,src
from factors import ids,pat,labels,match,relabel

def index(x):
    assert x.bit_count()==1
    return x.bit_length()-1

def tag(x):
    return 2*abs(x)+int(x<0)

def run(n,p,q):
    name=f'residual-{n}'
    w=pat(p,q)
    info=[None,(0,(),())]
    original,reduce=r.Formula.add,r.reduce_overlap
    th={}
    def thresholds(g,ok,pairs):
        th.update(currentframe().f_back.f_locals['thresholds'])
        reduce(g,ok,pairs)
    def record(self,*cl):
        k=len(self.clauses)
        original(self,*cl)
        if len(self.clauses)==k: return
        f=currentframe().f_back
        d=f.f_locals
        line=f.f_lineno
        arg=()
        if line in (571,572):
            arg=d['j'],d['x']|d['y'],d['x'] if line==571 else d['y']
        elif line==575:
            arg=(d['j'],*[index(d[t]) for t in 'xyz'])
        elif line==588:
            arg=d['j'],d['used_d']|d['used_e']<<5,index(d['x']),index(d['y'])
        elif line==610:
            arg=d['j'],d['s'],d['t']
        elif line==617:
            arg=d['s'],
        elif line==513:
            arg=d['row'],d['a']
        elif line==82:
            arg=d['original'],d['image']
        info.append((line,cl,arg))
    r.Formula.add,r.reduce_overlap=record,thresholds
    try:
        g,_=r.residual(p,q)
    finally:
        r.Formula.add,r.reduce_overlap=original,reduce
    ok,ind,hist=g.residual_atoms
    assert len(info)==len(g.clauses)+1
    cited=set()
    for line in zlib.decompress((src/'proofs_r2'/f'{name}.z').read_bytes()).splitlines():
        terms=list(map(int,line.split()))
        cited.update(x for x in terms[terms.index(0)+1:] if x<=len(g.clauses))
    atoms={}
    def add(i,t):
        if i>1:
            assert atoms.setdefault(i,t)==t
    for (j,s),k in ok.items(): add(k,(s.bit_count(),j,s))
    for (j,s),pair in th.items():
        for k,z in enumerate(pair,1): add(z,(k,j,s))
    for s,k in ind.items(): add(k,(0,0,s))
    for j,d in enumerate(hist,1):
        for (x,y),k in d.items(): add(k,(3,j,x|y<<5))
    key=sum(((j<<12)|(k<<10)|s)<<(15*i) for i,(k,j,s) in atoms.items())
    pairs=[labels(p),labels(q)]
    actions={}
    for u in relabel(pairs,pairs):
        def read(j,t):
            return u>>(15*t+3*j)&7
        order=[]
        for j in range(5):
            for x in sorted(pairs[0][j]):
                for y in sorted(pairs[1][j]):
                    a,b=read(x,1),read(y,2)
                    if u>>45:a,b=b,a
                    order.append(ok[read(j,0),1<<a|32<<b])
        actions[tuple(order)]=u
    gates={v:p for p,v in g.gates.items()}
    aux={i:z for i,z in gates.items() if i not in atoms}
    assert sorted(set(atoms)|set(aux))==list(range(2,g.n+1))
    base=[f'''import Rota.Mix.Importer
import Rota.Certificates.Residual{n}

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
namespace Rota.Residual.Mix.Residual{n}
''']
    def show(x):
        i=abs(x)
        if i in atoms:
            k,j,s=atoms[i]
            z=f'fact m {k} {j} {s}'
        else:z=f'g{i} m'
        return ('¬ ' if x<0 else '')+z
    for i,terms in aux.items():
        assert len(terms)==2
        base.append(f'def g{i} (m : Model {w}) : Prop := '+' ∨ '.join(map(show,terms)))
    def tree(lo,hi):
        if hi-lo==1: return f'g{lo} m'
        mid=(lo+hi)//2
        return f'(if i < {mid} then {tree(lo,mid)} else {tree(mid,hi)})'
    def branches(lo,hi):
        if hi-lo<=36:
            base.append(f'def a{lo} (m : Model {w}) (i : Nat) : Prop := {tree(lo,hi)}')
            return f'a{lo} m i'
        mid=(lo+hi)//2
        return f'(if i < {mid} then {branches(lo,mid)} else {branches(mid,hi)})'
    assert len(aux)==max(aux)-min(aux)+1
    tr=branches(min(aux),max(aux)+1)
    base.append(f'def aux (m : Model {w}) (i : Nat) : Prop := if i = 1 then True else {tr}')
    base.append(f'end Rota.Residual.Mix.Residual{n}')
    out=[]
    for cid in sorted(cited):
        line,cl,arg=info[cid]
        if line==0:
            rule=[11]
        elif line in (571,572):
            rule=[0,-cl[0],cl[1],*arg]
        elif line==575:
            rule=[1,-cl[0],-cl[1],cl[2],cl[3],*arg]
        elif line==588:
            rule=[2,-cl[0],-cl[1],max(cl[2],0),*arg]
        elif line==610:
            j,s,t=arg
            k=next(k for k in (1,2) if th[j,t][k-1]==cl[1] and th[j,s][k-1]==-cl[2])
            rule=[3,-cl[0],max(cl[1],0),-cl[2],cl[3],j,s,t,k]
        elif line==617:
            s,=arg
            u,total=0,0
            for j in range(5):
                a,b=th[j,s]
                bound,z=(0,a) if a in cl else (1,b) if b in cl else (2,0)
                total+=bound
                u|=(bound+4*z)<<(15*j)
            assert total<2*s.bit_count()
            rule=[4,-cl[0],s,u]
        elif line==513:
            t,sets=arg
            before=pairs[:]
            before[t]=[frozenset(index(v)-5*t for v in r.bits(s)) for s in sets]
            v,u=match(before)
            def fetch(i,t):
                return u>>(3*i+15*t)&7
            vv=next((x,y) for _,x,y in ids if pat(x,y)==v)
            data=0
            for i in range(5):
                for row in (0,1):
                    a,b=fetch(i,row+1),fetch(vv[row][i],row+1)
                    mask=((1<<a)|(1<<b))<<(5*(row^(u>>45)))
                    z=ok[fetch(i,0),mask]
                    assert z==1 or -z in cl
                    data|=z<<(13*(i+5*row))
            rule=[5,v,u,data]
        elif line==82:
            orig,image=arg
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
            rule=[8,actions[image],*orig,*image,*chain]
        elif line in (68,69):
            v=cl[-1] if line==68 else -cl[0]
            if v in atoms:
                k,j,s=atoms[v]
                if line==68:
                    z=-cl[0]
                    _,_,t=atoms[z]
                    rule=[6,z,v,j,s,t,k]
                else:
                    ordered=list(reversed(list(combinations(r.bits(s),k))))
                    data=sum(ok[j,sum(m)]<<(13*i) for i,m in enumerate(ordered))
                    rule=[7,v,j,s,k,data]
            else:
                a,b=aux[v]
                rule=[12 if line==69 else 9 if cl[0]==-a else 10,v,tag(a),tag(b)]
        else: raise ValueError((cid,line))
        out.append(' '.join(map(str,rule)))
    base.append(f'justifyResidual Residual{n} {w} 0x{key:x} "'+';'.join(out)+'"')
    dest=Path(f'Rota/Mix/Residual{n}.lean')
    dest.write_text('\n'.join(base)+'\n')
    print(n,len(cited),len(aux),dest.stat().st_size,flush=True)
if __name__=='__main__':
    for n,p,q in ids:
        if len(sys.argv)==1 or str(n) in sys.argv:run(n,p,q)
