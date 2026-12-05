"""Contract the diagonal, the general comparison and the whole cyclic curve together."""
from base import *
from math import ceil

def bootstrap(a):
    prev=simplemenus();seed=load(a.seed);ab=dirs(seed);c=F(seed['c']);g=F(seed.get('general_trial',a.general))
    if a.thin:
        ab=[ab[i] for i in np.unique(np.linspace(0,len(ab)-1,a.thin).round().astype(int))]
    rays=np.array([float(y/x) for x,y in ab])
    x=np.array([float(c),float(g)]+[float(v) for v,_ in ab]);modes=['outer','gen','inner'];models=[]
    for mode in modes:
        names=prev[mode]|readmenus(mode,[D/'joint_support.json',D4/'tangent_menu.json',D4/'polar_inner.json',*a.menu])
        if mode=='outer':
            for n in prev['kl']:
                native=n[0].removeprefix('klself_')
                if native in ('cyc','cond','revcond','conv','revconv','bridge','match','mix','ensemble','general','sub','minor','column_gain'):
                    names.add((native,*n[1:]))
        models.append(build(mode,names,c,ab,g))
    for it in range(13):
        values=[];grad=[];used={}
        for s in models:
            p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));used[s.mode]=set()
            br={n:(dx,ds) for n,b,dx,ds in s.brs};iv={n:d for n,b,d in s.invs}
            for j in ([None] if s.mode!='inner' else range(len(ab))):
                norm=s.m.primary() if j is None else lin((1,xx),(rays[j],ss))
                v,_,sol=p.solve(norm);coordinates=sol.col_value;values.append(v);dg=np.zeros(len(x))
                def ev(r):return sum(float(v)*coordinates[p.idx[k]] for k,v in r.items())
                for n,z in active(p,sol):
                    if n[0] in BRANCH:
                        idx=n[-1];n=n[:-1];dx,ds=br[n]
                        dg[2+idx]+=z*(ev(dx)+rays[idx]*ev(ds))
                    elif n[0] in INVERSE:dg[int(n[0]=='general')]+=z*ev(iv[n])
                    used[s.mode].add(n)
                grad.append(dg)
        values=np.asarray(values);ratio=values/x
        print(it,'input',float(c),float(g),'output',*values[:2],'ratio',max(ratio),'directions',len(rays),flush=True)
        if max(ratio)<1-1.e-9:
            store(a.prefix+'_profile.json',dict(c=str(c),general_trial=str(g),curve=[[str(u),str(v)] for u,v in ab]))
            store(a.prefix+'_support.json',{k:sorted(v,key=repr) for k,v in used.items()})
        if max(ratio)<1 and max(abs(ratio-1))<2*a.margin:break
        diff=np.linalg.lstsq(np.eye(len(x))-np.array(grad),values*(1+a.margin)-x,rcond=1e-10)[0]
        if max(abs(diff)/x)>.25:diff*=.25/max(abs(diff)/x)
        x+=diff
        up=lambda u:F(ceil(u*10**6),10**6)
        c,g=map(up,x[:2]);ab=[(up(z),up(z*r)) for z,r in zip(x[2:],rays)]
        x=np.array([float(c),float(g)]+[float(v) for v,_ in ab])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--seed',default=D/'joint_profile.json');p.add_argument('--prefix',default='common')
    p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--margin',type=float,default=.000025)
    p.add_argument('--general',default='4.65');p.add_argument('--thin',type=int)
    bootstrap(p.parse_args())
