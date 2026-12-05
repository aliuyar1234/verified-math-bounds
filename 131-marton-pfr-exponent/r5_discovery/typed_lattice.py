"""Price source-aligned hyperplanes, longer coarsenings, and dual intervals of marked codes."""
from base import *
from minors import extract
from itertools import combinations
from functools import lru_cache
from random import Random
def genplanes(w,extra):
    d=len(w)
    if d<=5:return list(hyperplanes(w))
    masks={1<<i for i in range(d)}
    masks.update((1<<j)-1 for j in range(2,d+1));masks.update(((1<<j)-1)<<(d-j) for j in range(2,d+1))
    masks.update(sum(1<<j for j in range(d) if j%k==0) for k in (2,3,4))
    rng=Random(131+d)
    masks.update(rng.randrange(1,1<<d) for j in range(extra))
    res=[]
    for mask in masks:
        i=next(indices(mask));p=w[i]
        res.append((space(tuple(q^(p if mask>>j&1 else 0) for j,q in enumerate(w) if j!=i)),p))
    return res
def run(a):
    prev=simplemenus();mode=a.mode;pf=load(a.profile);ab=dirs(pf);c=F(a.cap);g=F('4.5688');one,two=F('4.8952'),F('5.2353')
    menu=prev[mode]|readmenus(mode,[D/f'orient_{mode}.json',D/f'minor_{mode}.json',D/f'channel_{mode}.json',D/'short5_support.json',D/f'overlap_{mode}.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g,one,two,c);probe=StaticSolver(s,float(c),np.asarray(ab,float),float(g));weights=Counter();reps={}
    for j in ([30,39,20,45,3] if mode=='inner' else [None]):
        _,_,sol=probe.solve(s.m.primary() if j is None else lin((ab[j][0],xx),(ab[j][1],ss)))
        for n,z in active(probe,sol):
            for f in extract(n):
                f=flag(*f)
                if mode not in ('gen','tworec'):f=compress(f)
                key=code_key(space(tuple(t<<1 for t in f[0])+((f[1]<<1|1),)),s.m.special)
                reps[key]=f;weights[key]+=z
    for it,(key,wt) in enumerate(weights.most_common(a.flags)):
        w,v=reps[key];n=widths((w,v));d=len(w)
        if n>46:continue
        def fixed(n):
            r=s.m.row(n,c,ab,g);k=('fixed',tuple(sorted(r.items())))
            if r and k not in s.seen:s.seen.add(k);s.base.append((n,r))
        def elementary(tag,*rest):
            if mode=='symrec':fixed(('tr_'+tag,*rest))
            else:
                kinds=(('XY'[rest[2]%2],) if tag=='klflag' else ('X','Y'))
                for kind in kinds:fixed(('qbound',kind,tag,*rest))
        def state(kk,vv):
            f=flag(kk,vv);s.inverse(('match',f,f))
            fixed(('qmatch',f) if mode=='tworec' else ('tr_match',f,f))
            for z in (0,*f[0][:3]):
                for j in list(indices(f[1]^z))[:3]:elementary('klflag',f,f[0],j,z)
        def cell(k,b,u):
            for x,y in ((b,u),(u,b),(b^u,b)):
                mid=join(k,x)
                s.branch(('cyc',mid,y,k));s.branch(('proxycyc',mid,y,k));state(mid,y)
                s.push(('sub',join(k,y),join(k,y^x)))
                for shift in (0,x):
                    for tag in ('cond','revcond'):elementary(tag,mid,y,k,shift)
        for low,b in genplanes(w,5):
            cell(low,b,v)
            shifts=vectors(w) if d<=4 else (0,b,*w[:3],*w[-3:])
            for t in shifts:
                for tag in ('cond','revcond'):elementary(tag,w,v,low,t)
            if len(low)<=7:
                for k,bb in genplanes(low,0)[:a.deep]:
                    for sh in (0,b,bb,b^bb):
                        for tag in ('cond','revcond'):elementary(tag,w,v,k,sh)
                    cell(k,v,b^bb)
        if n-len(w)<=5:
            unit=space(tuple(1<<j for j in indices(supp(w)|v)))
            ext=[]
            for e in unit:
                if reduce(e,space(w+tuple(ext))):ext.append(e)
            sides=list(vectors(tuple(ext)))
            for t in sides:
                if not reduce(t,join(w,v)):continue
                cell(w,v,t)
        if it%25==0:print(it,len(s.base),len(s.invs),len(s.brs),flush=True)
    sub=[ab[j] for j in [0,5,10,14,18,21,24,28,30,32,34,36,38,39,41,43,46,47]]
    s.invs=[entry for entry in s.invs if not(entry[0][0]=='match' and not entry[0][1][0] and entry[0][1][1].bit_count()==1)]
    if a.all_sources:sub=ab
    p=StaticSolver(s,float(c),np.asarray(sub,float),float(g));keep=set()
    for i in ([None] if mode!='inner' else [30,39,20,45,12,35,3]):
        norm=s.m.primary() if i is None else lin((ab[i][0],xx),(ab[i][1],ss))
        v,_,sol=p.solve(norm);keep|=geoms(p,sol);print(i,v,len(keep),flush=True);store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--mode',default='outer');a.add_argument('--cap',default='4.044');a.add_argument('--profile',default=D/'short5_profile.json');a.add_argument('--all-sources',action='store_true');a.add_argument('--flags',type=int,default=80);a.add_argument('--deep',type=int,default=4)
    a.add_argument('--menu',nargs='*',default=[]);a.add_argument('--output',required=True);run(a.parse_args())
