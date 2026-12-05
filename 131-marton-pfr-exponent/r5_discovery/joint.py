"""Find a simultaneous rational trial for the common diagonal and cyclic comparisons."""
from base import *
from math import ceil
import numpy as np

def joint(a):
    prev=simplemenus()
    seed=load(a.seed)
    c=F(seed["c"])
    curve=dirs(seed)
    general=F(a.general) if a.general else None
    if a.thin:
        curve=[curve[j] for j in np.unique(np.linspace(0,len(curve)-1,a.thin).round().astype(int))]
    rays=np.array([float(b/x) for x,b in curve])
    vals0=np.array([float(c)]+[float(x) for x,b in curve])
    models=[]
    for mode in (('kl' if a.kl else 'outer'),'inner'):
        names=prev[mode]|readmenus(mode,[D4/'tangent_menu.json',D4/'polar_inner.json',D4/'weighted_sample.json',D4/'separated_outer.json',D4/'fibring_outer.json',*a.menu])
        if mode=='kl':
            names|=readmenus('outer',[D/'joint_support.json',*a.menu])|prev['outer']
            names={('klupper',*n[1:]) if n[0]=='direct' else (n[0].removeprefix('klself_'),*n[1:]) for n in names if n[0]!='klplus'}
        if mode=='outer':
            for n in prev['kl']:
                native=n[0].removeprefix('klself_')
                if native in ('cyc','cond','revcond','conv','revconv','bridge','match','mix','ensemble','general','sub','minor','column_gain'):
                    names.add((native,*n[1:]))
        models.append(build(mode,names,c,curve,general or c+1))
    for it in range(12):
        vals=[];grad=[];used={}
        for s in models:
            used[s.mode]=set()
            p=StaticSolver(s,float(c),np.asarray(curve,float),float(general or c+1))
            branches={n:(dx,ds) for n,b,dx,ds in s.brs}; inverses={n:d for n,b,d in s.invs}
            for j in ([None] if s.mode!='inner' else range(len(curve))):
                norm=s.m.primary() if j is None else lin((1,xx),(rays[j],ss))
                v,_,sol=p.solve(norm)
                coordinates=sol.col_value
                vals.append(v);g=np.zeros(len(vals0))
                def ev(r):
                    return sum(float(b)*coordinates[p.idx[k]] for k,b in r.items())
                for n,z in active(p,sol):
                    if n[0] in BRANCH:
                        idx=n[-1];n=n[:-1];dx,ds=branches[n]
                        g[idx+1]+=z*(ev(dx)+rays[idx]*ev(ds))
                    elif n[0] in INVERSE and not (n[0]=='general' and general):
                        g[0]+=z*ev(inverses[n])
                    used[s.mode].add(n)
                grad.append(g)
        vals=np.asarray(vals);ratio=vals/vals0
        print(it,'input',float(c),'outer',vals[0],'ratio',max(ratio),'length',len(curve), 'cyclic near 4',min(curve,key=lambda z:abs(float(z[0])-4)),flush=True)
        if max(ratio)<1-1.e-9:
            store(a.prefix+'_profile.json',dict(c=str(c),curve=[[str(x),str(y)] for x,y in curve]))
            store(a.prefix+'_support.json',{k:sorted(v,key=repr) for k,v in used.items()})
        if max(ratio)<1 and max(abs(ratio-1))<2*a.margin:break
        diff=np.linalg.lstsq(np.eye(len(vals0))-np.array(grad),vals*(1+a.margin)-vals0,rcond=1e-10)[0]
        vals0+=diff*min(1,.23/max(abs(diff)/vals0))
        up=lambda x:F(ceil(x*10**6),10**6)
        c=up(vals0[0]);curve=[(up(x),up(x*r)) for x,r in zip(vals0[1:],rays)]
        vals0=np.array([float(c)]+[float(x) for x,b in curve])

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--seed',default=D4/'tangent_seed.json');p.add_argument('--prefix',default='joint')
    p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--margin',type=float,default=.000015)
    p.add_argument('--kl',action='store_true');p.add_argument('--general');p.add_argument('--thin',type=int)
    joint(p.parse_args())
