"""Measure the effect of the asymmetric source planes on the actual outer objective."""
from base import *
from fractions import Fraction
def run(a):
    prev=simplemenus();mode=a.mode;d=load(D/'short5_profile.json');ab=dirs(d);c=F('4.044');g=F('4.57');one,two=F('4.92'),F('5.255')
    menu=prev[mode]|readmenus(mode,[D/f'minor_{mode}.json',D/f'channel_{mode}.json',D/'short5_support.json',D/f'overlap_{mode}.json',D/f'orient_{mode}.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g,one,two,c)
    ps={tuple(round(t,8) for t in (a,b,c)) for a,b,c in load(D/'skew_planes.json') if abs(b-c)>.001}
    ps=ps|{(a,c,b) for a,b,c in ps}
    kept={}
    for n,base,x,total in s.brs:
        if n[0] not in ('cyc','anycyc','ucyc'):continue
        _,w,v,k=n;u=next(t for t in w if reduce(t,k));H=s.m.H if n[0]=='cyc' else s.m.U
        y=lin((1,H(join(k,v))),(1,H(w)),(-1,H(join(w,v))),(-1,H(k)));z=diff(total,y)
        for pp in ps:
            aa,bb,cc=pp;n0=('skew_input',n,pp)
            row=lin((1,base),(aa,x),(bb,y),(cc,z));s.base.append((n0,row))
    p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));v,_,sol=p.solve(s.m.primary());keep=geoms(p,sol)
    used=[n for n in keep if n[0]=='skew_input']
    print(mode,v,len(used),'of',len(ps),'sample',used[:3],flush=True);store('skew_used_'+mode+'.json',sorted(used,key=repr))
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--mode',default='outer');a.add_argument('--menu',nargs='*',default=[]);run(a.parse_args())
