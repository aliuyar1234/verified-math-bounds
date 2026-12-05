"""Insert KL tangents at the observed active cyclic slopes while retaining strict old-curve contraction."""
from base import *
from math import ceil
def main(a):
    prev=load(a.profile);ab=dirs(prev);B=F(prev['c']);cd=load(D/'release5_profile.json');g=F(a.general);c=F(cd['c']);base=dirs(cd)
    outer=simplemenus()['kl']|readmenus('kl',[D/'shortkl_support.json',D/'map4_menu.json',D/'star_kl.json',D/'grid_kl.json',D/'lattice_kl.json',*a.menu]);outer={n for n in outer if n[0]!='klplus'};outer|={('klself_'+n[0],*n[1:]) for n in outer if n[0] in ('match','mix','ensemble')}
    s=build('kl',outer,c,base+ab,g,kcap=B);po=StaticSolver(s,float(c),np.asarray(base+ab,float),float(g));v,_,sol=po.solve(s.m.primary());coords=sol.col_value
    br={n:(x,y) for n,b,x,y in s.brs};directions=Counter()
    for n,z in active(po,sol):
        if n[0] in BRANCH:
            def ev(row):return sum(float(v)*coords[po.idx[q]] for q,v in row.items())
            x,y=map(ev,br[n[:-1]])
            if x+y>1.e-7 and min(x,y)>-1.e-8:directions[round(max(0,min(1,x/(x+y))),5)]+=z*(x+y)
    src=readmenus('inner',[a.support,D/'lattice_inner.json',D/'shearer_inner.json',D/'cluster_sub.json',D/'short5_support.json',*a.menu]);s=build('inner',src,B,ab,g);p=StaticSolver(s,float(B),np.asarray(ab,float),float(g))
    grid=dict(directions.most_common(45));grid.update({float(t):.005 for t in np.linspace(.015,.985,25)});allp=[];keep=set()
    for t,wt in grid.items():
        val,(aa,bb),sl=p.solve(t,1-t)
        if min(aa,bb)>0:
            allp.append((aa,bb));keep|=geoms(p,sl)
    dom=np.array([[t,1-t] for t in grid]);initial=(dom@np.array(ab,float).T).min(axis=1);env=initial.copy();pool=np.array(allp)*(1.000044);score=dom@pool.T
    chosen=[]
    for i in range(a.add):
        gains=np.maximum(0,(env[:,None]-score)/initial[:,None]);j=np.argmax((gains*(.003+np.array(list(grid.values())))[:,None]).max(axis=0))
        if gains[:,j].max()<1.e-6:break
        chosen.append(pool[j]);env=np.minimum(env,score[:,j])
    up=lambda f:str(F(ceil(f*10**6),10**6))
    d=dict(c=str(B),curve=prev['curve']+[[up(x),up(y)] for x,y in chosen])
    store(a.prefix+'_profile.json',d);store(a.prefix+'_support.json',{'inner':sorted(src|keep,key=repr),'kl':sorted(outer,key=repr)})
    new=base+dirs(d);s=build('kl',outer,c,new,g,kcap=B);po=StaticSolver(s,float(c),np.array(new,float),float(g));v,_,sol=po.solve(s.m.primary())
    print('selected',len(chosen),'target',float(B),'outer',v,flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--profile',default=D/'fixedfour_profile.json');a.add_argument('--support',default=D/'fixedfour_support.json')
    a.add_argument('--general',default='4.532');a.add_argument('--prefix',default='extra4');a.add_argument('--add',type=int,default=16);a.add_argument('--menu',nargs='*',default=[]);main(a.parse_args())
