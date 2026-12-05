"""Recover positive rational multipliers on all simultaneous source directions."""
from base import *
from argparse import ArgumentParser

def boot_exact(a):
    d=load(a.profile);names=load(a.support);c=F(d['c']);g=F(d['general_trial']);ab=dirs(d)
    d['identities']=[]
    for mode in ('outer','gen','inner'):
        s=build(mode,{freeze(n) for n in names[mode]},c,ab,g)
        p=StaticSolver(s,float(c),np.asarray(ab,float),float(g))
        for j in (range(len(ab)) if mode=='inner' else [None]):
            norm=s.m.primary() if j is None else lin((ab[j][0],xx),(ab[j][1],ss))
            tag=('outer' if mode=='outer' else 'genboot') if j is None else 'branch'+str(j)
            e=recover(p,norm,c,ab,g,tag,j)
            assert F(e['bound'])<(c if mode=='outer' else g if mode=='gen' else F(1))
            e['general']=str(g);d['identities'].append(e)
            print(tag,float(F(e['bound'])),len(e['weights']),flush=True)
    put(a.output,d)
if __name__=='__main__':
    p=ArgumentParser();p.add_argument('--profile',required=True);p.add_argument('--support',required=True);p.add_argument('--output',required=True)
    boot_exact(p.parse_args())
