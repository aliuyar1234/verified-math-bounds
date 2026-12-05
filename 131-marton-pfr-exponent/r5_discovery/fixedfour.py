"""Contract cyclic directions at a fixed KL trial using explicitly instantiated active rows."""
from base import *
from math import ceil
def main(a):
    d=load(R/'r5_weights.json');ab=[tuple(map(F,p)) for p in d['kl_curve']];B=F(a.cap);g=F('4.5688')
    rays=np.array([float(y/x) for x,y in ab]);x=np.array([float(v) for v,w in ab]);N=len(x)
    names=set()
    for e in d['identities']:
        if e['id'].startswith('klbranch') or e['id'].startswith('branch'):
            names.update(freeze(n) for n,i in e['weights'])
    native={n[:-1] if n[0] in BRANCH else n for n in names}
    extras=readmenus('inner',a.menu)-native
    for n in extras:
        if n[0] in BRANCH:
            for j in range(0,N,2):names.add(n+(j,))
        else:names.add(n)
    ss0=old.Search.empty('inner');m=ss0.m
    raw={}
    for n in names:
        z=n[:-1] if n[0] in BRANCH else n
        if z in raw:continue
        if n[0] in BRANCH:
            b,da,db=[m.row(z+(j,),F(0),ss0.ab,F(0)) for j in range(3)]
            raw[z]=(b,diff(da,b),diff(db,b))
        else:raw[z]=(m.row(n,B,ab,g),)
    for it in range(7):
        model=old.Search.empty('inner');model.m=m;rows=[]
        for n in sorted(names,key=repr):
            if n[0] in BRANCH:
                b,dx,ds=raw[n[:-1]];aa,bb=ab[n[-1]];row=lin((1,b),(float(aa),dx),(float(bb),ds))
            else:row=raw[n][0]
            rows.append((n,row))
        model.base=rows;p=StaticSolver(model,float(B),np.asarray(ab,float),float(g));vs=[];gg=[];selected=set()
        for j in range(N):
            v,_,sol=p.solve(lin((1,xx),(rays[j],ss)));vs.append(v);coordinates=sol.col_value;dg=np.zeros(N)
            for n,z in active(p,sol):
                selected.add(n[:-1] if n[0] in BRANCH else n)
                if n[0] in BRANCH:
                    k=n[-1];b,dx,ds=raw[n[:-1]]
                    def ev(r):return sum(float(v)*coordinates[p.idx[i]] for i,v in r.items())
                    dg[k]+=z*(ev(dx)+rays[k]*ev(ds))
            gg.append(dg)
        vs=np.array(vs);ratio=vs/x
        print(it,'trial',float(B),'ratio',max(ratio),'least',min(ratio),'rows',len(p.rows),flush=True)
        if max(ratio)<1-1.e-9:
            store(a.prefix+'_profile.json',dict(c=str(B),curve=[[str(u),str(v)] for u,v in ab]))
            store(a.prefix+'_support.json',{'inner':sorted(selected,key=repr)})
        if max(ratio)<1 and max(abs(ratio-1))<.00005:break
        x+=np.linalg.solve(np.eye(N)-np.array(gg),vs*(1.000017)-x)
        up=lambda u:F(ceil(u*10**6),10**6)
        ab=[(up(t),up(t*r)) for t,r in zip(x,rays)];x=np.array([float(u) for u,v in ab])
    # Feed the strongest valid curve back to the full KL comparison.
    data=load(D/(a.prefix+'_profile.json'));ab=dirs(data);whole=dirs(d)+ab
    c=F('4.034265');base=simplemenus()['kl']|readmenus('kl',a.menu)|readmenus('kl',[D/'terminal_menu.json',D/'shortkl_support.json'])
    base={n for n in base if n[0]!='klplus'};base|={('klself_'+n[0],*n[1:]) for n in base if n[0] in ('match','mix','ensemble')}
    s=build('kl',base,c,whole,g,kcap=B);p=StaticSolver(s,float(c),np.asarray(whole,float),float(g));v,_,sol=p.solve(s.m.primary())
    print('target map',float(B),v,flush=True)
    data=load(D/(a.prefix+'_support.json'));data['kl']=sorted(geoms(p,sol),key=repr);store(a.prefix+'_support.json',data)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--prefix',default='fixedfour');a.add_argument('--cap',default='3.9999');a.add_argument('--menu',nargs='*',default=[]);main(a.parse_args())
