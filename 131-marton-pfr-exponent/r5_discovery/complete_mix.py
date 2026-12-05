"""Populate joint sum entropies before pricing every interior simplex mixture through size four."""
from base import *
from minors import extract
from itertools import combinations
def run(a):
    prev=simplemenus();mode=a.mode;pf=load(D/'short5_profile.json');ab=dirs(pf);c=F('4.044');g=F('4.57');one,two=F('4.92'),F('5.255')
    tw=mode=='tworec';sym=mode=='symrec';rec=tw or sym
    menu=prev[mode]|readmenus(mode,[D/f'orient_{mode}.json',D/f'minor_{mode}.json',D/f'channel_{mode}.json',D/'short5_support.json',D/f'overlap_{mode}.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g,one,two,c);probe=StaticSolver(s,float(c),np.asarray(ab,float),float(g))
    flags={};weights=Counter()
    for j in ([30,39,20] if mode=='inner' else [None]):
        _,_,sol=probe.solve(s.m.primary() if j is None else lin((ab[j][0],xx),(ab[j][1],ss)))
        for n,z in active(probe,sol):
            for f in extract(n):
                f=flag(*f)
                if mode not in ('gen','tworec'):f=compress(f)
                key=code_key(space(tuple(t<<1 for t in f[0])+((f[1]<<1|1),)),s.m.special)
                flags[key]=f;weights[key]+=z
    fs=list(dict.fromkeys([((),1),*([((),2)] if tw else []),*[flags[k] for k,n in weights.most_common(a.flags)]]))
    def reg(n):
        if n[0].startswith(('q','tr_')):
            r=s.m.row(n,c,ab,g);k=('fixed',tuple(sorted(r.items())))
            if r and k not in s.seen:s.seen.add(k);s.base.append((n,r))
        else:register(s,n)
    def reps(f):
        w,v=f;rr=vectors(w) if len(w)<=6 else (0,*w)
        return sorted(set(v^t for t in rr),key=lambda u:(u.bit_count(),u))[:3]
    for i,f in enumerate(fs):
        off=widths(f);off+=off%2 if mode in ('gen','tworec') else 0
        for other in fs[:i+1]:
            h=shifted(other,off);w,v=f;z,u=h;W=space(w+z)
            for x in reps(f):
                for y in reps(h):
                    root=x^y
                    for K in ((),w,z):
                        s.push(('sub',W,join(K,root)))
                if w:s.push(('sub',w,(x,)))
            for z0 in (f,h):
                s.push(('sub',join(W,z0[1]),join(W,v^u)))
            if i>=1:
                if tw:
                    reg(('qcouple',f,h,'1/2','0'));reg(('qcouple',f,h,'1/2','1'));reg(('qpair',f,h,'X'));reg(('qpair',f,h,'Y'))
                elif sym:reg(('tr_mix',f,h,'1/2'))
                else:reg(('mix',f,h,'1/2'))
            for ref in fs[:4]:
                reg(('triangle',f,ref,other))
    print('flags',len(fs),'base',len(s.base),flush=True)
    for it in range(8):
        p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));v,_,sol=p.solve(s.m.primary() if mode!='inner' else lin((ab[30][0],xx),(ab[30][1],ss)))
        def ev(r):return sum(float(x)*sol.col_value[p.idx[k]] for k,x in r.items()) if set(r)<=p.idx.keys() else np.nan
        DM=[];cost=[];bx=[];by=[]
        for f in fs:
            off=widths(f);off+=off%2 if mode in ('gen','tworec') else 0
            DM.append([ev(s.m.distance(f,shifted(h,off))) for h in fs])
            if tw:
                cost.append(ev(lin((1,s.m.h(f)),(-F(1,2),s.m.H((1,))),(-F(1,2),s.m.H((2,))))))
                bx.append(ev(s.m.Jref('X',f)));by.append(ev(s.m.Jref('Y',f)))
            elif sym:cost.append(ev(lin((2,s.m.transfer.R(f)),(1,s.m.h(f)),(-1,s.m.H((1,))))))
            else:cost.append(ev(s.m.cost(f)))
        dm=np.array(DM)*float(one if rec else c);cost=np.array(cost);bx=np.array(bx);by=np.array(by)
        cuts=[];tested=0
        for k in (2,3,4):
            for idx in combinations(range(len(fs)),k):
                ids=list(idx);C=cost[ids];M=dm[np.ix_(ids,ids)]
                if not(np.isfinite(C).all() and np.isfinite(M).all()):continue
                tested+=1
                if tw:
                    if not(np.isfinite(bx[ids]).all() and np.isfinite(by[ids]).all()):continue
                    cand=[np.diff([0,*q,8])/8 for q in combinations(range(1,8),k-1)]
                else:
                    KKT=np.block([[2*M,np.ones((k,1))],[np.ones((1,k)),np.zeros((1,1))]])
                    try:vec=np.linalg.solve(KKT,np.r_[-C,1])[:-1]
                    except np.linalg.LinAlgError:continue
                    cand=[vec]
                for vec in cand:
                    if min(vec)<.003:continue
                    charge=float(C@vec+vec@M@vec);alpha=np.zeros(k)
                    if tw:
                        left=1.
                        for j in np.argsort(bx[ids]-by[ids]):
                            alpha[j]=min(left,2*vec[j]);left-=alpha[j]
                        charge+=float(alpha@bx[ids]+(2*vec-alpha)@by[ids])
                    if charge>=v-1.e-6:continue
                    rat=[F(float(z)).limit_denominator(100) for z in vec[:-1]];rat.append(1-sum(rat))
                    if min(rat)<=0:continue
                    if tw:
                        ar=[F(float(z)).limit_denominator(8) for z in alpha]
                        n=('qensemble',tuple((fs[j],str(x),str(y)) for j,x,y in zip(ids,rat,ar)))
                    else:n=('tr_ensemble' if sym else 'ensemble',tuple((fs[j],str(x)) for j,x in zip(ids,rat)))
                    if n not in menu:cuts.append((charge,n))
        used=geoms(p,sol);store(a.output,{mode:sorted(used,key=repr)})
        print(it,'objective',v,'cliques',tested,'violations',len(cuts),'multicomponent',sum(n[0] in ('qensemble','tr_ensemble','ensemble') and len(n[1])>=3 for n in used),flush=True)
        if not cuts:break
        for score,n in sorted(cuts,key=lambda z:z[0])[:80]:
            if n not in menu:menu.add(n);reg(n)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--mode',default='outer');p.add_argument('--flags',type=int,default=20);p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--output',required=True)
    run(p.parse_args())
