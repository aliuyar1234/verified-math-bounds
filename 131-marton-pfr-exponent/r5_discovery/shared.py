"""Price quotient planes of a common label and three independent posterior inputs."""
from base import *
from polar import parity,star
from itertools import combinations_with_replacement
from functools import lru_cache

def experiment(s,fs,shapes):
    p=[];labels=[];off=1
    for f in fs:
        w,v=shifted(f,off);off+=widths(f);p.append(v);labels.extend(w)
    p=(1,*p);labels=space(tuple(labels))
    @lru_cache(None)
    def vec(x):return sum(p[i] for i in indices(x))
    @lru_cache(None)
    def W(z):return space(labels+tuple(map(vec,z)))
    for t,planes,pairs,flags in shapes:
        for i,j in pairs:s.push(('usub',W(i),W(j)))
        for w,v,subs in flags:
            ww=W(w);vv=vec(v)
            for k,b in subs:
                kk=W(k)
                s.branch(('anycyc',ww,vv,kk))
                for u in (0,b):
                    for tag in ('ucond','urevcond'):
                        s.push((tag,ww,vv,kk,vec(u)))
        high=W(t)
        if 1 not in high:
            s.push(('drop',high))
            s.push(('uminfo',high))
    # Single-C vs independent-copy Shannon comparisons of every composition.
    for k in range(1,len(fs)+1):
        for subset in combinations(range(len(fs)),k):
            raw=tuple((p[j+1],) for j in subset)
            s.push(('usub_multi',raw))

def main(a):
    prev=simplemenus();d=load(D/'joint_profile.json');ab=dirs(d);c=F(d['c'])
    menu=prev['inner']|readmenus('inner',[D/'joint_support.json',D4/'tangent_menu.json',*a.menu])
    s=build('inner',menu,c,ab,c+1)
    # Keep all labelled spaces of a four-bit kernel: strongly asymmetric leaves occur.
    ts=old.spaces(4,('C','a','b','d'));shapes=[]
    for t in ts:
        pls=list(hyperplanes(t));pairs=[(w,z) for (w,_),(z,_) in combinations(pls,2)]
        flags=[(w,v,list(hyperplanes(w))) for w,v in pls]
        shapes.append((t,pls,pairs,flags))
    raw=parity(1);fs=[parity(i) for i in (1,2,3,4,5,6,8,10,12,16,24,32)]
    if not a.onlyparity:fs+= [star(i) for i in (2,3,4,5,6,8)]+[((3,),5),((6,10),3),((15,),3),((3,12),5)]
    pats=list(dict.fromkeys((f,g,h) for f in fs for g,h in [(raw,raw),(parity(2),raw),(parity(2),parity(2)),(f,raw),(f,f),(star(2),raw)] if sum(map(widths,(f,g,h)))<=a.width))
    if a.start or a.n:pats=pats[a.start:(a.start+a.n if a.n else None)]
    print('patterns',len(pats),'kernel spaces',len(ts),flush=True)
    for i,pat in enumerate(pats):
        experiment(s,pat,shapes)
        if i%10==0:print(i,len(s.base),len(s.brs),flush=True)
    print('geoms',len(s.base),len(s.brs),flush=True)
    sub=[ab[j] for j in [0,10,23,32,40,47,50,59,61,64,67,70,74,79,81]]
    p=StaticSolver(s,float(c),np.asarray(sub,float));keep=set()
    for i in (61,74,40,67,81,50,32,10,70):
        val,_,sol=p.solve(lin((ab[i][0],xx),(ab[i][1],ss)));keep|=geoms(p,sol)
        print(i,val,len(keep),flush=True);store(a.output,{'inner':sorted(keep,key=repr)})
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--width',type=int,default=36);p.add_argument('--start',type=int,default=0);p.add_argument('--n',type=int)
    p.add_argument('--onlyparity',action='store_true');p.add_argument('--menu',nargs='*',default=[])
    p.add_argument('--output',default='shared.json')
    main(p.parse_args())
