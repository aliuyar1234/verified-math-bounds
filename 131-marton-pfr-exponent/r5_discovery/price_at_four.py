"""Measure which row families change the KL comparison precisely at an input coefficient of four."""
from base import *
def main():
    d=load(R/'r5_weights.json');ab=dirs(d);kab=[tuple(map(F,v)) for v in d['kl_curve']];curve=ab+kab
    r={e['id']:F(e['bound']) for e in d['identities']};c=round_up(r['outer'],10**6);g=round_up(min(r['genboot'],r['gen']),10**6)
    parts=['shortkl_support','orient_kl','ranktwo_kl','multi_kl_5_12','multi_kl_6_20','complete_kl','lattice_kl','fresh','homogeneous_kl','mixture_kl']
    base=simplemenus()['kl'];base={n for n in base if n[0]!='klplus'};menus=[readmenus('kl',[D/(nm+'.json')]) for nm in parts]
    for i in [None,*range(len(parts))]:
        ns=set(base)
        for t,menu in enumerate(menus):
            if t!=i:ns|=menu
        ns={n for n in ns if n[0]!='klplus'}
        ns|={('klself_'+n[0],*n[1:]) for n in ns if n[0] in ('match','mix','ensemble')}
        s=build('kl',ns,c,curve,g,kcap=F(4));p=StaticSolver(s,float(c),np.asarray(curve,float),float(g));v,_,sol=p.solve(s.m.primary())
        print('full' if i is None else parts[i],v,flush=True)
        if i is None:
            ac=sorted(active(p,sol),key=lambda z:-z[1]);store('at_four_active.json',[[n,w] for n,w in ac])
if __name__=='__main__':main()
