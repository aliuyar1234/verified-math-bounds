"""Evaluate the below-four descent with both universal and common cyclic witnesses."""
from base import *
def run(a):
    prev=load(R/'r5_weights.json');d=load(a.profile);ab=dirs(d);B=F(d['c']);cd=load(a.common)
    curve=dirs(cd)+ab;c=F(cd['c']);g=F(a.general)
    menu=simplemenus()['kl']|readmenus('kl',[D/'terminal_menu.json',D/'shortkl_support.json',D/'lattice_kl.json',D/'fresh.json',D/'mixture_kl.json',*a.menu])
    menu={n for n in menu if n[0]!='klplus'};menu|={('klself_'+n[0],*n[1:]) for n in menu if n[0] in ('match','mix','ensemble')}
    for cap in map(F,a.caps):
        sc=max(F(1),cap/B);cc=dirs(cd)+[(sc*x,sc*y) for x,y in ab];s=build('kl',menu,c,cc,g,kcap=cap)
        # Exclude the circular identity K(P) <= cap*d(P,P) at the raw input.
        s.base=[(n,r) for n,r in s.base if not(n[0]=='klself_match' and not n[1][0] and n[1][1].bit_count()==1)]
        p=StaticSolver(s,float(c),np.asarray(cc,float),float(g));v,_,sol=p.solve(s.m.primary());keep=geoms(p,sol)
        print(float(cap),v,len(keep),flush=True);store(a.output,{'kl':sorted(keep,key=repr)})
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--profile',default=D/'fixedfour_profile.json');a.add_argument('--common',default=D/'release5_profile.json');a.add_argument('--general',default='4.532')
    a.add_argument('--caps',nargs='*',default=['4.004','4','3.999','3.995']);a.add_argument('--menu',nargs='*',default=[]);a.add_argument('--output',default='map4_menu.json');run(a.parse_args())
