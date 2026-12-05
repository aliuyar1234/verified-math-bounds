"""Price all rank-three and dual quotient intervals in five- and six-channel substituted kernels."""
from base import *
from polar import parity,star
from itertools import permutations
from functools import lru_cache
def run(a):
    prev=simplemenus();mode=a.mode;pf=load(D/'short5_profile.json');ab=dirs(pf);c=F('4.044');g=F('4.57')
    menu=prev[mode]|readmenus(mode,[D/f'orient_{mode}.json',D/f'minor_{mode}.json',D/f'channel_{mode}.json',D/'short5_support.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g)
    fs0=[parity(1),parity(2),star(2),parity(3),star(3),((3,),5),((6,10),3),((15,),3),((3,12),5),((3,5),9),parity(4),star(4)]
    n=a.size
    pats=[]
    for f in fs0:
        for h in fs0[:3]:
            for mult in [1,2,n-1,n]:
                ps=(f,)*mult+(h,)*(n-mult)
                if ps not in pats:pats.append(ps)
    pats=pats[a.start:a.start+a.batch]
    def state(W,v):
        f=flag(W,v);s.inverse(('match',f,f))
        if mode=='kl':
            s.push(('klpos',f))
            for sh in (0,*f[0][:2]):
                for i in list(indices(f[1]^sh))[:2]:s.push(('klflag',f,f[0],i,sh))
        else:
            for sh in (0,*f[0][:2]):s.push(('direct',f,f[1]^sh))
    for j,ps in enumerate(pats):
        colors=tuple(str(fs0.index(f)) for f in ps)
        tops=old.spaces(n,colors)
        pp=[];off=0
        for f in ps:pp.append(shifted(f,off));off+=widths(f)
        labels=space(tuple(t for w,v in pp for t in w))
        @lru_cache(None)
        def vec(u):return sum(pp[i][1] for i in indices(u))
        @lru_cache(None)
        def W(z):return space(labels+tuple(map(vec,z)))
        for top in tops:
            if len(top) not in (2,3):continue
            for mid,v in hyperplanes(top):
                for low,b in hyperplanes(mid):
                    for vector,hi,lo in ((v,mid,low),(None,orth(mid,n),orth(top,n))):
                        if vector is None:
                            vector=next(t for t in orth(low,n) if reduce(t,hi))
                        ww=W(hi);vv=vec(vector);kk=W(lo);bb=next(r for r in ww if reduce(r,kk))
                        s.branch(('cyc',ww,vv,kk));state(ww,vv)
                        s.push(('sub',join(kk,vv),join(kk,vv^bb)))
                        for sh in (0,bb):
                            for tag in ('cond','revcond'):s.push((tag,ww,vv,kk,sh))
        print(j,colors,len(s.base),len(s.invs),len(s.brs),flush=True)
    sub=[ab[j] for j in [0,5,10,14,18,21,24,28,30,32,34,36,38,39,41,43,46,47]]
    p=StaticSolver(s,float(c),np.asarray(sub,float),float(g));keep=set()
    for i in ([None] if mode!='inner' else [30,39,20,45,12,35,3]):
        norm=s.m.primary() if i is None else lin((ab[i][0],xx),(ab[i][1],ss))
        v,_,sol=p.solve(norm);keep|=geoms(p,sol);print(i,v,len(keep),flush=True);store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--mode',default='outer');p.add_argument('--size',type=int,default=5)
    p.add_argument('--start',type=int,default=0);p.add_argument('--batch',type=int,default=8)
    p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--output',required=True)
    run(p.parse_args())
