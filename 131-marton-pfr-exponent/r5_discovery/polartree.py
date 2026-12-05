"""Generate recursively closed series/parallel channels and their three-input quotient intervals."""
from base import *
from polar import parity,star
from r3_network import merge
from functools import lru_cache
def run(a):
    prev=simplemenus();mode=a.mode;pf=load(D/'short5_profile.json');ab=dirs(pf);c=F('4.044');g=F('4.57')
    menu=prev[mode]|readmenus(mode,[D/f'orient_{mode}.json',D/f'minor_{mode}.json',D/f'channel_{mode}.json',D/'short5_support.json',D/f'overlap_{mode}.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g)
    species={1:[parity(1)]}
    def key(f):return code_key(space(tuple(t<<1 for t in f[0])+((f[1]<<1|1),)),s.m.special)
    for n in range(2,a.max+1):
        pool={}
        for i in range(1,n//2+1):
            for f in species[i]:
                for h in species[n-i]:
                    v=shifted(h,i)
                    for tag in ('S','P'):
                        z=merge(f,v,tag);pool.setdefault(key(z),z)
        species[n]=list(pool.values())
    print('channel counts',[len(v) for v in species.values()],flush=True)
    polar=[parity(1)]
    for depth in range(5):
        oldp=polar;polar=[]
        for f in oldp:
            for tag in ('S','P'):
                z=merge(f,shifted(f,widths(f)),tag);polar.append(z)
        if depth>=2:species.setdefault(2**(depth+1),[]).extend(polar)
    small=[((),1),parity(2),star(2),parity(3),star(3),((3,),5),((6,10),3)]
    def state(z):
        f=flag(*z);w,v=f;s.inverse(('match',f,f))
        if mode=='kl':
            s.push(('klpos',f))
            for t in (0,*w[:2]):
                for i in list(indices(v^t))[:2]:s.push(('klflag',f,w,i,t))
        else:
            for t in (0,*w[:2]):s.push(('direct',f,v^t))
    def combine(f,h):
        w,v=f;z,u=h;K=space(w+z);L=join(K,v^u)
        for t in ('conv','revconv'):
            s.push((t,f,h));s.push((t,h,f))
        for t in ('cond','revcond'):
            s.push((t,L,v,w,0));s.push((t,L,u,z,0))
        for A,B in ((v,u),(u,v),(v^u,u)):
            mid=join(K,B);s.branch(('cyc',mid,A,K));state((mid,A))
    specieslist=list(dict.fromkeys(f for n,fs in species.items() for f in fs))
    for j,f in enumerate(specieslist):
        state(f)
        for h in small[:a.partners]:
            if widths(f)+widths(h)>58:continue
            hh=shifted(h,widths(f));combine(f,hh)
            for t in small[:3]:
                tt=shifted(t,widths(f)+widths(h));K=space(f[0]+hh[0]+tt[0]);ox,oy,oz=f[1],hh[1],tt[1]
                for x,y,z in ((ox,oy,oz),(oy,ox,oz),(oz,ox,oy)):
                    for lo,b,u in ((K,x^y,z^y),(join(K,x^y^z),x,y),(K,x^y,z)):
                        for B,A in ((b,u),(u,b),(u^b,b)):
                            mid=join(lo,B);s.branch(('cyc',mid,A,lo));state((mid,A))
                            s.push(('sub',join(lo,A),join(lo,A^B)))
                            for sh in (0,B):
                                for tag in ('cond','revcond'):s.push((tag,mid,A,lo,sh))
        if j%100==0:print(j,len(s.base),len(s.invs),len(s.brs),flush=True)
    sub=[ab[j] for j in [0,5,10,14,18,21,24,28,30,32,34,36,38,39,41,43,46,47]]
    p=StaticSolver(s,float(c),np.asarray(sub,float),float(g));keep=set()
    for i in ([None] if mode!='inner' else [30,39,20,45,12,35,3]):
        norm=s.m.primary() if i is None else lin((ab[i][0],xx),(ab[i][1],ss))
        v,_,sol=p.solve(norm);keep|=geoms(p,sol);print(i,v,len(keep),flush=True);store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--mode',default='outer');a.add_argument('--max',type=int,default=5);a.add_argument('--partners',type=int,default=3)
    a.add_argument('--menu',nargs='*',default=[]);a.add_argument('--output',required=True);run(a.parse_args())
