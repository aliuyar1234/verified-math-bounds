"""Price full and conditional coordinate covers around observed codes and label-sheared copies."""
from base import *
from random import Random
from itertools import combinations
def run(a):
    prev=simplemenus();mode=a.mode;pf=load(D/'short5_profile.json');ab=dirs(pf);c=F('4.044');g=F('4.57');one,two=F('4.92'),F('5.255')
    menu=prev[mode]|readmenus(mode,[D/f'orient_{mode}.json',D/f'minor_{mode}.json',D/f'channel_{mode}.json',D/'short5_support.json',D/f'overlap_{mode}.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g,one,two,c);p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));weights=Counter();reps={}
    for j in ([30,39,20] if mode=='inner' else [None]):
        _,_,sol=p.solve(s.m.primary() if j is None else lin((ab[j][0],xx),(ab[j][1],ss)))
        for n,v in active(p,sol):
            for prefix in ('H','U'):
                oldfun=getattr(s.m,prefix)
                def observe(w):
                    w=space(tuple(w));base=space(tuple(r>>1 for r in w)) if prefix=='U' else w
                    if base:
                        key=(prefix,code_key(base,s.m.colors))
                        if key not in reps:reps[key]=base
                        weights[key]+=v
                    return oldfun(w)
                setattr(s.m,prefix,observe)
                s.m.h.cache_clear()
                s.m.row(n,c,ab,g)
                setattr(s.m,prefix,oldfun)
    rng=Random(131)
    for it,(key,wt) in enumerate(weights.most_common(a.codes)):
        ww=reps[key];n=len(ww)
        if n>40:continue
        for un in [False,True] if mode=='inner' else [False]:
            w=tuple(r<<1 for r in ww) if un else ww
            tag='ushearer' if un else 'shearer'
            for mix in range(3):
                order=list(w)
                if mix==1:order.reverse()
                if mix==2:
                    rng.shuffle(order)
                    for j in range(len(order)-1):
                        if rng.randrange(2):order[j]^=order[j+1]
                for rank in sorted({2,3,4,5,6,n//2,n-1,n}):
                    if not 1<=rank<=n:continue
                    forms=tuple(order[:rank]);k=space(tuple(order[rank:]))
                    if len(forms)>=2:s.push((tag,k,forms))
                    if un:
                        for m in set([1,2,3,rank//2,rank]):
                            if not 1<=m<=rank:continue
                            new=1
                            for b in forms[:m]:new^=b
                            s.push((tag,k,forms+(new,)))
        if it%100==0:print(it,len(s.base),flush=True)
    p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));keep=set()
    for i in ([None] if mode!='inner' else [30,39,20,45,12,35,3]):
        norm=s.m.primary() if i is None else lin((ab[i][0],xx),(ab[i][1],ss))
        v,_,sol=p.solve(norm);keep|=geoms(p,sol);print(i,v,len(keep),Counter(n[0] for n in keep if 'shearer' in n[0]),flush=True);store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--mode',default='inner');a.add_argument('--codes',type=int,default=300)
    a.add_argument('--menu',nargs='*',default=[]);a.add_argument('--output',required=True);run(a.parse_args())
