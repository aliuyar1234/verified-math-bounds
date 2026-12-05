"""Price both covering and revealing input coordinates in marked binary codes."""
from base import *
from r3_columns import price_cols
from r5_cert import orth
from itertools import combinations
from functools import lru_cache

def extract(n):
    k,*a=n
    if k.startswith('tr_'):return extract((k[3:],*a))
    if k.startswith('klself_'):return extract((k[7:],*a))
    if k=='qbound':return extract((a[1],*a[2:]))
    if k in ('cond','revcond','cyc','proxycyc'):return [(a[0],a[1])]
    if k in ('match','mix','conv','revconv','bridge','general','qcouple','qpair','qmix'):return list(a[:2])
    if k in ('direct','klflag','klupper','qmatch','proxymatch','klpos'):return [a[0]]
    if k=='proxycap':return list(a[1:])
    return []
def masks(w,v):
    full=supp(w)|v;axis=list(indices(full));n=len(axis)
    out=set(1<<j for j in axis)
    for j in [2,3,4,6,n//2,n//3]:
        if not 0<j<n:continue
        out.update(sum(1<<i for i in t) for t in (axis[:j],axis[-j:],axis[::j]))
    for z in [w,join(w,v)]:
        for cols in [z,orth(space(tuple(remap(x,tuple(axis)) for x in z)),n)]:
            if cols is not z:
                cols=tuple(sum(1<<axis[i] for i in indices(x)) for x in cols)
            groups={}
            for i in axis:
                k=tuple(bool(x>>i&1) for x in cols)
                groups[k]=groups.get(k,0)|1<<i
            out.update(groups.values())
            out.update(x|y for x,y in combinations(list(groups.values())[:10],2))
    if n<=7:out.update(sum(1<<i for i in q) for k in range(2,n) for q in combinations(axis,k))
    return sorted({u for z in out for u in (z,full^z) if u and u!=full},key=lambda z:(z.bit_count(),z))

def main(a):
    prev=simplemenus();mode=a.mode
    pf=load(D/'joint_profile.json');ab=dirs(pf);c=F('4.10');g=F('4.68') if mode not in ('outer','inner') else c+1
    menu=prev[mode]|readmenus(mode,[D/'joint_support.json',D/'expand_outer.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    curr=build(mode,menu,c,ab,g,F('5.0455'),F('5.3747'),c)
    sub=[ab[j] for j in [0,5,10,16,19,23,25,28,32,39,40,44,47,50,53,55,59,61,64,67,70,74,77,80,81]]
    names=Counter();reps={}
    for n in menu:
        for f in extract(n):
            f=flag(*f)
            if mode not in ('gen','tworec','two'):f=compress(f)
            w,v=f;k=code_key(space(tuple(t<<1 for t in w)+((v<<1|1),)),curr.m.special)
            reps[k]=f;names[k]+=1
    def reg(n):
        if n[0].startswith(('q','tr_')):
            r=curr.m.row(n,c,sub,g);k=tuple(sorted(r.items()))
            if r and k not in curr.seen:curr.seen.add(k);curr.base.append((n,r))
        else:register(curr,n)
    def cond(W,v,Z,shift):
        for k in ('cond','revcond'):
            if mode in ('tworec','symrec'):
                for kind in (('X','Y') if mode=='tworec' else ('X',)):
                    reg(('qbound',kind,k,W,v,Z,shift) if mode=='tworec' else ('tr_'+k,W,v,Z,shift))
            else:reg((k,W,v,Z,shift))
    def state(z,u):
        f=flag(z,u)
        reg(('match',f,f))
        if mode in ('symrec','tworec'):
            reg(('tr_match',f,f) if mode=='symrec' else ('qmatch',f))
        return f
    for j,(k,wt) in enumerate(names.most_common(a.flags)):
        w,v=reps[k];full=supp(w)|v
        for mask in masks(w,v):
            low=intersection(w,tuple(1<<i for i in reversed(tuple(indices(full^mask)))))
            high=space(w+tuple(1<<i for i in indices(mask)))
            if reduce(v,high):
                cond(high,v,w,0)
                state(high,v)
            # If some representative of v avoids the removed coordinates, coarsen to it.
            base=space(tuple(1<<i for i in indices(full^mask)))
            z=intersection(join(w,v),base)
            if len(z)>len(low):
                u=next(t for t in z if reduce(t,low))
                cond(w,v,low,v^u)
                state(low,u)
            for k0,b in ((low,None),):
                if len(w)==len(k0)+1:
                    reg(('cyc',w,v,k0))
            if a.entropy:
                reg(('minor',join(w,v),mask))
                if w and not(mask&~supp(w)):reg(('minor',w,mask))
        if j%50==0:print(j,len(curr.base),len(curr.invs),len(curr.brs),flush=True)
    print('geoms',len(curr.base),len(curr.invs),len(curr.brs),flush=True)
    p=StaticSolver(curr,float(c),np.asarray(sub,float),float(g));keep=set()
    for i in ([None] if mode!='inner' else [61,74,50,40,32,10,67,81]):
        norm=curr.m.primary() if i is None else lin((ab[i][0],xx),(ab[i][1],ss))
        val,_,sol=p.solve(norm);keep|=geoms(p,sol)
        print(i,val,len(keep),flush=True);store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--mode',default='outer');p.add_argument('--flags',type=int,default=95);p.add_argument('--entropy',action='store_true')
    p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--output',required=True)
    main(p.parse_args())
