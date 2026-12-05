"""Reapply active binary comparisons inside selected posterior channels."""
from base import *
from polar import parity,star
from itertools import product as iprod
from functools import lru_cache

def geometry(n):
    k,*a=n
    if k in ('cond','revcond','cyc'):return supp(a[0])|a[1]|supp(a[2])|(a[3] if len(a)>3 else 0)
    if k=='sub':return supp(a[0])|supp(a[1])
    if k in ('match','mix','conv','revconv','bridge','general'):return supp(a[0][0])|a[0][1]|supp(a[1][0])|a[1][1]
    if k=='direct':return supp(a[0][0])|a[0][1]|a[1]
    return 0

def transform(n,axis,pattern):
    off=0; pp={}
    for i,f in zip(axis,pattern):
        pp[i]=shifted(f,off);off+=widths(f)
    if off>56:return
    def vec(v):return sum(pp[i][1] for i in indices(v))
    all_labels=tuple(row for f in pp.values() for row in f[0])
    def code(w):return space(all_labels+tuple(map(vec,w)))
    def fl(f):return flag(code(f[0]),vec(f[1]))
    k,*a=n
    if k=='sub':return k,code(a[0]),code(a[1])
    if k=='cyc':return k,code(a[0]),vec(a[1]),code(a[2])
    if k in ('cond','revcond'):return k,code(a[0]),vec(a[1]),code(a[2]),vec(a[3])
    if k=='direct':return k,fl(a[0]),vec(a[1])
    if k=='match':
        f=fl(a[0]);return k,f,f
    if k in ('conv','revconv','mix','general','bridge'):
        f,g=fl(a[0]),fl(a[1])
        if k=='bridge' and not reduce(f[1],space(f[0]+g[0]+(f[1]^g[1],))):return
        return k,f,g,*a[2:]

def main(a):
    prev=simplemenus();mode=a.mode
    pf=load(D4/'latest.json');ab=dirs(pf)
    if a.profile:ab=dirs(load(a.profile))
    c=F('4.19');g=F('4.73') if mode=='kl' else c+1
    menu=prev[mode].copy()
    if mode=='kl':
        menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    menu.update(readmenus(mode,a.menu))
    robust=sorted(set([0,5,10,16,19,23,25,28,32,39,40,44,47,50,53,55,59,61,64,67,70,74,77,80,81]))
    sub=[ab[j] for j in robust if j<len(ab)]
    s=build(mode,menu,c,sub,g)
    leaves=[parity(1),parity(2),star(2),parity(3),star(3),parity(4),star(4),((3,),5),((6,10),3),((15,),3),((3,12),5),((3,5),9),((3,12,5),1)]
    seeds=prev['outer']|prev['inner'] if mode=='inner' else prev['outer']
    base_inputs=load(R/'r4_weights.json')
    weight=Counter()
    for e in base_inputs['identities']:
        if e['id'] not in ('outer','branch61','branch74'):continue
        for n,i in e['weights']:
            n=freeze(n);n=n[:-1] if n[0] in BRANCH else n
            weight[n]+=float(F(int(i),int(e['weight_denominator'])))
    seeds=sorted(seeds,key=lambda n:-weight[n]);patterns={}
    for k in range(2,a.kernel+1):
        ps=set()
        for f in leaves[:a.leaves]:
            for h in leaves[:a.partners]:
                ps.add((f,)*k)
                for j in range(1,k):
                    ps.add((f,)*j+(h,)*(k-j))
                    ps.add((h,)*j+(f,)*(k-j))
                for block in (1,2,3):
                    ps.add(tuple((f,h)[(i//block)%2] for i in range(k)))
        patterns[k]=sorted(ps)
    for it,n in enumerate(seeds):
        axis=tuple(indices(geometry(n)))
        if len(axis) not in patterns:continue
        for z in patterns[len(axis)]:
            out=transform(n,axis,z)
            if out is None:continue
            t=out[0]
            if mode=='kl' and t=='direct':
                out=('klupper',*out[1:]);f=out[1];sh=f[1]^out[2]
                for i in list(indices(out[2]))[:3]:register(s,('klflag',f,f[0],i,sh))
            register(s,out)
        if it%100==0:print('input',it,'base',len(s.base),'branch',len(s.brs),flush=True)
    print('geometry',len(s.base),len(s.invs),len(s.brs),flush=True)
    p=StaticSolver(s,float(c),np.asarray(sub,float),float(g))
    u=set()
    for ray in ([None] if mode!='inner' else [float(ab[i][1]/ab[i][0]) for i in (61,74,50,40,25,10,67,81)]):
        v,_,sol=p.solve(s.m.primary() if ray is None else lin((1,xx),(ray,ss)))
        u|=geoms(p,sol)
        print('objective',ray,v,'support',len(u),flush=True)
        store(a.output,{mode:sorted(u,key=repr)})
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--mode',default='outer');p.add_argument('--kernel',type=int,default=6)
    p.add_argument('--leaves',type=int,default=7);p.add_argument('--partners',type=int,default=3)
    p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--profile');p.add_argument('--output',required=True)
    main(p.parse_args())
