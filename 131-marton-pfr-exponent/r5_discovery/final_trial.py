"""Measure the universal fixed point with the already certified profile at a shared input cap."""
from base import *
def main(a):
    d=load(R/'r5_weights.json');ab=dirs(d);kab=[tuple(map(F,v)) for v in d['kl_curve']];B=F(d['kl_trial']);r={e['id']:F(e['bound']) for e in d['identities']}
    c=round_up(r['outer'],10**6);g=round_up(min(r['genboot'],r['gen']),10**6)
    menu=simplemenus()['kl']|readmenus('kl',a.menu);menu={n for n in menu if n[0]!='klplus'};menu|={('klself_'+n[0],*n[1:]) for n in menu if n[0] in ('match','mix','ensemble')}
    for cap in (F('4.0322'),F('4.02'),F('4.0')):
        sc=max(F(1),cap/B);curve=ab+[(sc*x,sc*y) for x,y in kab];s=build('kl',menu,c,curve,g,kcap=cap)
        p=StaticSolver(s,float(c),np.asarray(curve,float),float(g));v,_,sol=p.solve(s.m.primary());keep=geoms(p,sol)
        print(float(cap),v,len(keep),flush=True);store('terminal_menu.json',{'kl':sorted(keep,key=repr)})
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--menu',nargs='*',default=[]);main(a.parse_args())
