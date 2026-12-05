"""Numerically check the self-consistent one- and two-law bounds before exact recovery."""
from base import *
def main(a):
    d=load(a.profile);ab=dirs(d);c=F(d['c']);g=F(d['general_trial']);prev=simplemenus()
    stages=[(mode,prev[mode]|readmenus(mode,a.menu)) for mode in ('symrec','tworec')]
    vec=np.asarray([float(a.one),float(a.two)])
    for i in range(6):
        vals=[];grad=[];used={}
        for mode,ns in stages:
            s=build(mode,ns,c,ab,g,F(str(vec[0])),F(str(vec[1])))
            p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));v,_,sol=p.solve(s.m.primary());vals.append(v);used[mode]=geoms(p,sol)
            def value(r):return sum(float(x)*sol.col_value[p.idx[k]] for k,x in r.items())
            dv=np.zeros(2)
            for n,z in active(p,sol):
                if not n[0].startswith(('tr_','q')):continue
                for j,cap in enumerate(('reference_cap','pair_cap')):
                    orig=getattr(s.m,cap);setattr(s.m,cap,orig+1)
                    r1=s.m.row(n,c,ab,g);setattr(s.m,cap,orig);r0=s.m.row(n,c,ab,g)
                    dv[j]+=z*value(diff(r1,r0))
            grad.append(dv)
        print(i,vec,vals,flush=True)
        store(a.output,{k:sorted(v,key=repr) for k,v in used.items()})
        change=np.linalg.solve(np.eye(2)-np.asarray(grad),np.array(vals)-vec)
        vec+=change
        if max(abs(change))<1e-6:break
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--profile',default=D/'short5_profile.json');p.add_argument('--one',default='4.94');p.add_argument('--two',default='5.27')
    p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--output',default='entropic_support.json');main(p.parse_args())
