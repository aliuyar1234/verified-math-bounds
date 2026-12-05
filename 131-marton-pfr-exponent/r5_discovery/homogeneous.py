"""Reinstantiate complete outer supports in homogeneous conditioned posterior leaves."""
from expand import *
from minors import extract
from polar import parity,star
def source_width(n):
    k=n[0]
    if k in ('pos','minor','column_gain'):return supp(n[1]).bit_length()
    if k=='fiberpos':return widths(n[1])*supp(n[2]).bit_length()
    if k in ('noise_gain','series_gain','triangle'):return sum(map(widths,n[1:]))
    if k=='channel_loss':return (supp(n[1])|n[2]|n[4]|supp(n[5][0])|n[5][1]).bit_length()
    if k=='match':return 2*widths(n[1])
    return geometry(n).bit_length()
def main(a):
    prev=simplemenus();mode=a.mode;pf=load(D/'coupled_profile.json');ab=dirs(pf);c=F('4.06');g=F('4.60')
    menu=prev[mode]|readmenus(mode,[D/f'minor_{mode}.json',D/f'distance_{mode}.json',D/'joint_support.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g)
    source=prev['outer']|readmenus('outer',[D/'coupled_support.json',D/'channel_outer.json',D/'minor_outer.json',D/'grow_outer.json'])
    weight=Counter();reps={}
    for e in load(R/'r4_weights.json')['identities']:
        if e['id'] not in ('branch61','branch74','outer','klstep18') or e['mode']!=mode:continue
        for n,i in e['weights']:
            for f in extract(freeze(n)):
                f=compress(f);key=code_key(space(tuple(t<<1 for t in f[0])+((f[1]<<1|1),)),s.m.special)
                reps[key]=f;weight[key]+=float(F(int(i),int(e['weight_denominator'])))
    fs=list(dict.fromkeys([parity(2),star(2),parity(3),star(3),parity(4),star(4),((3,),5),((6,10),3),((15,),3),*[reps[k] for k,n in weight.most_common(45)]]))
    fs=[f for f in fs if widths(f)>1][a.start:a.start+a.leaves]
    for j,f in enumerate(fs):
        for n in source:
            ax=tuple(indices(geometry(n)))
            if widths(f)*source_width(n)>a.width:continue
            if n[0] in ('direct','minor','pos','fiberpos','column_gain','triangle','channel_loss','noise_gain','series_gain'):
                register(s,('lift_ineq',f,n));continue
            if not ax:continue
            out=transform(n,ax,(f,)*len(ax))
            if out is not None:register(s,out)
        print(j,widths(f),len(s.base),len(s.brs),flush=True)
    # All common supporting rays materially used for the R4 outer and inner optima.
    sub=ab
    p=StaticSolver(s,float(c),np.asarray(sub,float),float(g));keep=set()
    for i in ([None] if mode!='inner' else [30,39,20,45,12,35,3]):
        norm=s.m.primary() if i is None else lin((ab[i][0],xx),(ab[i][1],ss))
        v,_,sol=p.solve(norm);keep|=geoms(p,sol)
        print(i,v,len(keep),Counter(n[0] for n in keep if n[0]=='lift_ineq'),flush=True)
        store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--mode',default='outer');p.add_argument('--start',type=int,default=0);p.add_argument('--leaves',type=int,default=22);p.add_argument('--width',type=int,default=66)
    p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--output',required=True)
    main(p.parse_args())
