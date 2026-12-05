"""Price quadratic mixtures of up to four marked channels on the active entropy coordinates."""
from minors import *
from scipy.optimize import minimize
from itertools import combinations
def main(a):
    prev=simplemenus();mode=a.mode;pf=load(D/'coupled_profile.json');ab=dirs(pf);c=F('4.0459');g=F('4.58')
    rec=mode in ('symrec','tworec');tw=mode=='tworec'
    one,two=F('4.965'),F('5.29')
    menu=prev[mode]|readmenus(mode,[D/f'minor_{mode}.json',D/f'distance_{mode}.json',D/'joint_support.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g,one,two,c)
    fs={}
    def addflag(f,score):
        f=flag(*f)
        if mode not in ('gen','tworec','two'):f=compress(f)
        if widths(f)>55:return
        key=code_key(space(tuple(t<<1 for t in f[0])+((f[1]<<1|1),)),s.m.special)
        prevscore=fs.get(key,(f,0))[1];fs[key]=(f,score+prevscore)
    test=StaticSolver(s,float(c),np.asarray(ab,float),float(g));_,_,sol=test.solve(s.m.primary())
    for n,z in active(test,sol):
        for f in extract(n):addflag(f,z)
    flags=[f for f,wt in sorted(fs.values(),key=lambda z:-z[1])[:a.flags]]
    for f in [((),1),*([((),2)] if tw else [])]:
        if f not in flags:flags.append(f)
    print('flags',len(flags),flush=True)
    for it in range(5):
        p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));v,_,sol=p.solve(s.m.primary())
        def ev(r):
            if all(i in p.idx for i in r):return sum(float(x)*sol.col_value[p.idx[i]] for i,x in r.items())
            return np.nan
        costs=[];bx=[];by=[];dm=[]
        for f in flags:
            n=widths(f);n+=n%2 if mode in ('gen','tworec') else 0
            dm.append([ev(s.m.distance(f,shifted(q,n))) for q in flags])
            if tw:
                bx.append(ev(s.m.Jref('X',f)));by.append(ev(s.m.Jref('Y',f)))
                costs.append(ev(lin((1,s.m.h(f)),(-F(1,2),s.m.H((1,))),(-F(1,2),s.m.H((2,))))))
            elif mode=='symrec':
                costs.append(ev(lin((2,s.m.transfer.R(f)),(1,s.m.h(f)),(-1,s.m.H((1,))))))
            else:costs.append(ev(s.m.cost(f)))
        dm=np.array(dm);costs=np.array(costs);bx=np.array(bx);by=np.array(by)
        def charge(form,probs,scores):
            base=costs[list(form)]@probs;alpha=np.zeros(len(form))
            if tw:
                cap=1.
                for j in np.argsort(bx[list(form)]-by[list(form)]):
                    alpha[j]=min(cap,2*probs[j]);cap-=alpha[j]
                base+=alpha@bx[list(form)]+(2*probs-alpha)@by[list(form)]
            return base+float(one if rec else c)*probs@scores@probs,alpha
        cuts=[];tested=0
        for size in (2,3,4):
            for form in combinations(range(len(flags)),size):
                ix=list(form); scores=dm[np.ix_(ix,ix)]
                if not np.all(np.isfinite(scores)) or not np.all(np.isfinite(costs[ix])):continue
                if tw and (not np.all(np.isfinite(bx[ix])) or not np.all(np.isfinite(by[ix]))):continue
                tested+=1
                # A finite rational simplex grid preserves reproducibility and includes interior 3/4-way moves.
                from itertools import combinations as cutpoints
                denominator=12 if size<=3 else 8
                for cuts0 in cutpoints(range(1,denominator),size-1):
                    nums=np.diff([0,*cuts0,denominator]);pp=nums/denominator
                    score,alpha=charge(form,pp,scores)
                    if score>=v-1.e-6:continue
                    weights=[F(int(z),denominator) for z in nums]
                    if tw:
                        alpha=[F(round(x*denominator),denominator) for x in alpha]
                        name=('qensemble',tuple((flags[j],str(x),str(y)) for j,x,y in zip(form,weights,alpha)))
                    else:
                        name=(('tr_ensemble' if rec else 'ensemble'),tuple((flags[j],str(x)) for j,x in zip(form,weights)))
                    cuts.append((score,name))
        print(it,'objective',v,'cliques',tested,'violations',len(cuts),flush=True)
        keep=geoms(p,sol);store(a.output,{mode:sorted(keep,key=repr)})
        if not cuts:break
        for val,n in sorted(cuts,key=lambda z:z[0])[:100]:
            if n in menu:continue
            menu.add(n)
            if n[0]=='ensemble':s.inverse(n)
            else:s.base.append((n,s.m.row(n,c,ab,g)))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--mode',default='tworec');p.add_argument('--flags',type=int,default=26)
    p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--output',required=True)
    main(p.parse_args())
