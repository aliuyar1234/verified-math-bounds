"""Price entropy inequalities of three independent flagged channels on known code coordinates."""
from minors import *
from polar import parity,star
from itertools import combinations_with_replacement
def main(a):
    prev=simplemenus();mode=a.mode;pf=load(D/'coupled_profile.json');ab=dirs(pf);c=F('4.06');g=F('4.60')
    menu=prev[mode]|readmenus(mode,[D/f'minor_{mode}.json',D/'joint_support.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g,F('5.015'),F('5.315'),c)
    d=load(R/'r4_weights.json');weights=Counter();reps={}
    for e in d['identities']:
        if e['id'] not in ('branch61','branch74','outer','klstep18','symstep16','twostep16','genstep12') or e['mode']!=mode:continue
        for n,i in e['weights']:
            for f in extract(freeze(n)):
                f=flag(*f)
                if mode not in ('gen','tworec','two'):f=compress(f)
                key=code_key(space(tuple(t<<1 for t in f[0])+((f[1]<<1|1),)),s.m.special)
                reps[key]=f;weights[key]+=float(F(int(i),int(e['weight_denominator'])))
    fs=list(dict.fromkeys([((),1),*([((),2)] if mode in ('gen','tworec','two') else []),*[reps[k] for k,n in weights.most_common(a.flags)]]))
    if not fs:return
    print('flags',len(fs),flush=True)
    for i,f in enumerate(fs):
        for j,h in enumerate(fs[:i+1]):
            for g0 in fs[:a.centers]:
                if widths(f)+widths(g0)+widths(h)>210:continue
                for tag in ('triangle','noise_gain','series_gain'):register(s,(tag,f,g0,h))
    print('geoms',len(s.base),flush=True)
    sub=ab
    p=StaticSolver(s,float(c),np.asarray(sub,float),float(g));keep=set()
    for i in ([None] if mode!='inner' else [30,39,20,45,12,35,3]):
        norm=s.m.primary() if i is None else lin((ab[i][0],xx),(ab[i][1],ss))
        v,_,sol=p.solve(norm);keep|=geoms(p,sol)
        print(i,v,len(keep),Counter(n[0] for n in keep if n[0] in ('triangle','noise_gain','series_gain')),flush=True)
        store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--mode',default='outer');p.add_argument('--flags',type=int,default=30);p.add_argument('--centers',type=int,default=6)
    p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--output',required=True)
    main(p.parse_args())
