"""Price nonuniform-reference KL bounds with one- and two-observation refinements of every active flag."""
from base import *
from minors import extract
from itertools import combinations
from random import Random
def run(a):
    pf=load(D/'short5_profile.json');ab=dirs(pf);c=F('4.044');g=F('4.57');mode='kl'
    menu=simplemenus()[mode]|readmenus(mode,[D/'shortkl_support.json',D/'orient_kl.json',D/'channel_kl.json',D/'ranktwo_kl.json',D/'overlap_kl.json',D/'complete_kl.json',*a.menu])
    menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g);p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));_,_,sol=p.solve(s.m.primary())
    flags={};weights=Counter()
    for n,z in active(p,sol):
        for f in extract(n):
            f=compress(f);key=code_key(space(tuple(t<<1 for t in f[0])+((f[1]<<1|1),)),s.m.special)
            flags[key]=f;weights[key]+=z
    for it,(key,wt) in enumerate(weights.most_common(a.flags)):
        f=flags[key];w,v=f;n=widths(f)+1
        if n>39:continue
        axis=list(range(n));unit=[1<<i for i in axis]
        # Quotient representatives of all 1/2/3-copy observations and the accessible long parities.
        ts=set(unit+[sum(sub) for sub in combinations(unit,2)])
        if n<=12:ts.update(sum(sub) for sub in combinations(unit,3))
        if n<=6:ts.update(range(1,1<<n))
        ts.update(((1<<j)-1) for j in range(2,n+1))
        ts.update((1<<n)-1^((1<<j)-1) for j in range(2,n))
        ts=sorted({reduce(r,w) for r in ts if reduce(r,w) not in (0,reduce(v,w))},key=lambda r:(r.bit_count(),r))
        levels={w}
        for e in ts:levels.add(join(w,e))
        for e,b in combinations(ts[:(18 if n<=9 else 7)],2):
            z=space(w+(e,b))
            if reduce(v,z):levels.add(z)
        for L in levels:
            if not reduce(v,L):continue
            u0=reduce(v,L)
            possible={u0^z for z in (vectors(L) if len(L)<=5 else (0,*L))}
            possible.update(z for z in unit if not reduce(z^v,L))
            for u in sorted(possible,key=lambda q:(q.bit_count(),q))[:8]:
                if not u:continue
                for j in list(indices(u))[:4]:
                    s.push(('klflag',f,L,j,u^v))
                    # The entropy loss is the mutual information across the three middle spaces.
                    bit=1<<j;k=intersection(L,tuple(1<<l for l in reversed(axis) if l!=j))
                    s.push(('sub',L,join(k,u)))
                    if len(L)!=len(k)+1:continue
                    b=next(t for t in L if reduce(t,k))
                    if a.cyc:s.branch(('cyc',L,u,k))
                    s.push(('sub',join(k,u),join(k,u^b)))
            if len(L)==len(w)+1:
                s.push(('sub',L,join(w,v)))
        if it%20==0:print(it,len(s.base),len(s.brs),flush=True)
    sub=[ab[j] for j in [0,5,10,14,18,21,24,28,30,32,34,36,38,39,41,43,46,47]]
    p=StaticSolver(s,float(c),np.asarray(sub,float),float(g));v,_,sol=p.solve(s.m.primary());keep=geoms(p,sol)
    print(v,len(keep),sum(n[0]=='klflag' and tuple(n[1][0])!=tuple(n[2]) for n in keep),flush=True);store(a.output,{'kl':sorted(keep,key=repr)})
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--flags',type=int,default=65);a.add_argument('--cyc',action='store_true');a.add_argument('--menu',nargs='*',default=[]);a.add_argument('--output',default='fresh.json');run(a.parse_args())
