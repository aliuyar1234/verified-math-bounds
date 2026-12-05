"""Price new cyclic rays directly at the active entropy coordinates of the four objectives."""
from base import *
from math import ceil
def main(a):
    d=load(a.profile);curve=dirs(d);c=F(d['c']);g=F(d['general_trial']);prev=simplemenus()
    points=Counter()
    for mode in ('outer','kl','symrec','tworec'):
        ns=prev[mode]|readmenus(mode,a.menu)
        if mode=='kl':ns={(n[0].removeprefix('klself_'),*n[1:]) for n in ns if n[0]!='klplus'}
        s=build(mode,ns,c,curve,g,F('4.905'),F('5.245'),c)
        p=StaticSolver(s,float(c),np.asarray(curve,float),float(g));v,_,sol=p.solve(s.m.primary())
        br={n:(x,y) for n,b,x,y in s.brs}
        def ev(r):return sum(float(x)*sol.col_value[p.idx[k]] for k,x in r.items())
        for n,z in active(p,sol):
            if n[0] not in BRANCH:continue
            u,v=map(ev,br[n[:-1]])
            if min(u,v)<-1e-8 or u+v<1e-10:continue
            t=round(min(1.,max(0.,u/(u+v))),6);points[t]+=z*(u+v)
    s=build('inner',prev['inner']|readmenus('inner',a.menu),c,curve,g);p=StaticSolver(s,float(c),np.asarray(curve,float),float(g));pool=[];keep=set()
    ts=dict(points.most_common(85));ts.update({float(t):.01 for t in np.linspace(.005,.995,28)})
    for t,wt in ts.items():
        v,(aa,bb),sol=p.solve(t,1-t)
        if min(aa,bb)<=0:continue
        pool.append((aa,bb));keep|=geoms(p,sol)
    budget=a.add
    xx0=np.array(list(ts));domain=np.column_stack([xx0,1-xx0]);base=(domain@np.asarray(curve,float).T).min(axis=1);env=base.copy()
    cand=np.asarray(pool)*(1+.00004);tab=domain@cand.T;chosen=[]
    for i in range(budget):
        gain=np.maximum(0,(env[:,None]-tab)/base[:,None]);sc=(np.asarray(list(ts.values()))[:,None]+.005)*gain
        j=np.argmax(sc.max(axis=0))
        if gain[:,j].max()<1.e-6:break
        chosen.append(cand[j]);env=np.minimum(env,tab[:,j])
    up=lambda v:str(F(ceil(v*10**6),10**6))
    result=d.copy();result['curve']+= [[up(u),up(v)] for u,v in chosen]
    store(a.prefix+'_seed.json',result);store(a.prefix+'_menu.json',{'inner':sorted(keep,key=repr)})
    print('sampled',len(ts),'added',len(chosen),'max relative reduction',max((base-env)/base),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--profile',default=D/'common_profile.json');p.add_argument('--add',type=int,default=22)
    p.add_argument('--prefix',default='tangent5');p.add_argument('--menu',nargs='*',default=[]);main(p.parse_args())
