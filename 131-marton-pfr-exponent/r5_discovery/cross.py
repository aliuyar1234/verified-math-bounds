"""Price cyclic comparisons with upper bounds on same-label sums and difference vectors."""
from base import *
from polar import parity,star
from minors import extract
from itertools import chain
def main(a):
    prev=simplemenus();mode=a.mode;pf=load(D/'short5_profile.json');ab=dirs(pf);c=F(pf['c']);g=F(pf['general_trial'])
    menu=prev[mode]|readmenus(mode,[D/f'orient_{mode}.json',D/f'minor_{mode}.json',D/f'channel_{mode}.json',D/'short5_support.json',D/f'overlap_{mode}.json'])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g);src=build('inner',prev['inner']|readmenus('inner',[D/'short5_support.json',D/'orient_inner.json',D/'ranktwo_inner.json']),c,ab,g)
    lp=StaticSolver(src,float(c),np.asarray(ab,float),float(g));H=lp.h;offset=len(lp.active)
    def row(expr,l,u):
        H.addRow(l,u,len(expr),np.array([lp.idx[k] for k in expr],np.int32),np.array(list(expr.values()),float))
    row(xx,0,0);row(ss,0,0)
    anchors=[]
    for side in ('parity','star'):
        for k in [2,3,4,5,6,7,8,10,12,16,24,32]:
            if k==2 and side=='star':continue
            w=(parity(k)[1],) if side=='parity' else star(k)[0]
            rr=src.m.H(w)
            if set(rr)<=lp.idx.keys():anchors.append((side,k));row(rr,-highspy.kHighsInf,highspy.kHighsInf)
    fs=list(dict.fromkeys([((),1),((),3),((3,),1),*list(f for n in menu for f in extract(n) if widths(f)<=10)]))[:65]
    ps={}
    for n,base,x,y in s.brs:
        if n[0]!='cyc':continue
        f=flag(n[1],n[2]);hh=s.m.h(f)
        terms=[]
        for gg in fs:
            other=shifted(gg,widths(f));W=space(f[0]+other[0]);conv=s.m.h((W,f[1]^other[1]))
            terms.append((diff(conv,s.m.h(gg)),diff(s.m.h(gg),hh)))
        ps[n]=(base,x,y,terms)
    cuts=set()
    for it in range(10):
        p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));v,_,sol=p.solve(s.m.primary())
        def ev(r):return sum(float(x)*sol.col_value[p.idx[k]] for k,x in r.items()) if set(r)<=p.idx.keys() else None
        added=0;worst=0;binding=0
        for n,(base,x,y,terms) in ps.items():
            va,vb=ev(x),ev(y)
            if va is None or vb is None:continue
            H.changeRowBounds(offset,va,va);H.changeRowBounds(offset+1,vb,vb)
            vals=[(ev(u),ev(t)) for u,t in terms];derived=[]
            for j,(side,k) in enumerate(anchors):
                candidates=[(k*gain+(1 if side=='parity' else k-1)*delta,i) for i,(gain,delta) in enumerate(vals) if gain is not None and delta is not None]
                val,idx=min(candidates,default=(highspy.kHighsInf,None))
                H.changeRowBounds(offset+2+j,-highspy.kHighsInf,val);derived.append(idx)
            H.run()
            if H.getModelStatus()!=highspy.HighsModelStatus.kOptimal:continue
            ds=H.getSolution().row_dual[offset:]
            if not any(abs(w)>1e-8 for w in ds[2:]):continue
            binding+=1;res=H.getObjectiveValue()+ev(base)
            if res >= -1e-7:continue
            extra=[(1,base),(ds[0],x),(ds[1],y)]
            for coeff,(side,k),idx in zip(ds[2:],anchors,derived):
                if idx is not None and abs(coeff)>1.e-9:
                    gain,delta=terms[idx];extra.extend([(coeff*k,gain),(coeff*(1 if side=='parity' else k-1),delta)])
            r=lin(*extra);key=(n,tuple(round(w,7) for w in ds),tuple(derived))
            if key not in cuts:s.base.append((('cross',len(cuts)),r));cuts.add(key);added+=1;worst=min(worst,res)
        print(it,v,'new',added,'binding',binding,'worst',worst,flush=True)
        if not added:break
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--mode',default='outer');main(p.parse_args())
