"""Close the two-parameter surface of independent repeated-posterior blocks seen in the KL dual."""
from base import *
from polar import parity,star
from itertools import combinations_with_replacement
from functools import lru_cache
def run(a):
    pf=load(D/'shortkl_profile.json');ab=dirs(pf);c=F('4');g=F('4.5688');mode=a.mode
    menu=simplemenus()[mode]|readmenus(mode,[D/'terminal_menu.json',D/'shortkl_support.json',D/'lattice_kl.json',D/'lattice_inner.json',D/'lattice_outer.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g);ns=list(range(1,a.size+1))+[n for n in (24,28,32) if n>a.size]
    for m in (0,1,2,3,4,6,8):
        if m>a.noises:continue
        for i,j in combinations_with_replacement(ns,2):
            if i+j+m>65:continue
            base=(1<<m)-1;f=shifted(star(i),m);h=shifted(star(j),m+i);w,v=f;z,u=h
            K=space(w+z);out=base^v^u
            if i>1 and j>1:
                for step in (1,2,4,8):
                    if step>=min(i,j):continue
                    wa=shifted(star(i-step),m)[0];zb=shifted(star(j-step),m+i)[0]
                    s.push(('sub',join(space(wa+z),out),join(space(w+zb),out)))
            if m:
                p=parity(m)
                for mid,left,right in [(p,star(i),star(j)),(star(i),p,star(j)),(star(j),p,star(i))]:
                    s.push(('noise_gain',left,mid,right))
                if i==j:
                    single=flag(w,base^v);s.inverse(('match',single,single))
                    if mode=='kl':s.push(('klflag',single,single[0],0,0))
                    else:s.push(('conv',p,f));s.push(('revconv',p,f))
            if i>1 and j>1:
                # A mutual-information loss in one block contracts after the other independent posterior is added.
                for step in (1,3):
                    if i>step:
                        wk=shifted(star(i-step),m)[0]
                        s.push(('channel_loss',w,base^v,wk,0,h))
                    if j>step:
                        zk=shifted(star(j-step),m+i)[0]
                        s.push(('channel_loss',z,base^u,zk,0,f))
            for z0,u0 in ((w,v),(z,u)):
                s.push(('sub',K,join(z0,out)))
            if m and i==j:
                # A three-way quotient between the independent blocks and their external noise.
                for v0,b in ((base,v^u),(v^u,base),(base^v,u),(base^u,v)):
                    mid=join(K,b);s.branch(('cyc',mid,v0,K))
                    for shift in (0,b):
                        for tag in ('cond','revcond'):s.push((tag,mid,v0,K,shift))
            if not m:
                for v0,b in ((v,u),(u,v),(v^u,u)):
                    mid=join(K,b);s.branch(('cyc',mid,v0,K))
        print(m,len(s.base),len(s.invs),len(s.brs),flush=True)
    s.invs=[entry for entry in s.invs if not(entry[0][0]=='match' and not entry[0][1][0] and entry[0][1][1].bit_count()==1)]
    p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));keep=set()
    for j in ([30,39,20,45,12] if mode=='inner' else [None]):
        v,_,sol=p.solve(s.m.primary() if j is None else lin((ab[j][0],xx),(ab[j][1],ss)));keep|=geoms(p,sol)
        print(j,v,len(keep),flush=True);store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--mode',default='kl');a.add_argument('--size',type=int,default=18);a.add_argument('--noises',type=int,default=4)
    a.add_argument('--menu',nargs='*',default=[]);a.add_argument('--output',default='star_kl.json');run(a.parse_args())
