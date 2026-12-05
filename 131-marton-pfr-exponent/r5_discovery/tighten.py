"""Append finite universal KL improvements and repeat the uniform comparison at the same cap."""
from kl_exact import *
from minors import extract
def tighten(a):
    d=load(a.input);ab=dirs(d);kab=[tuple(map(F,p)) for p in d['kl_curve']];B=F(d['kl_trial']);out=d['identities']
    assert out[-1]['id']=='kluniform';out.pop()
    r={e['id']:F(e['bound']) for e in out}
    c=round_up(r['outer'],10**6);g=round_up(min(r['genboot'],r['gen']),10**6)
    b=min(v for k,v in r.items() if k in ('outer','kl') or k.startswith('klstep'))
    ns=simplemenus()['kl']|readmenus('kl',a.menu)
    for e in out:
        if e['id'].startswith('klstep'):
            for n,w in e['weights']:
                n=freeze(n);ns.add(n[:-1] if n[0] in BRANCH else n)
    ns={n for n in ns if n[0]!='klplus'};ns|={('klself_'+n[0],*n[1:]) for n in ns if n[0] in ('match','mix','ensemble')}
    fs={flag(*f) for n in ns for f in extract(n)}
    first=max(int(k[6:]) for k in r if k.startswith('klstep'))+1
    for i in range(a.steps+1):
        cap=round_up(b,10**7);scale=max(F(1),cap/B);curve=ab+[(scale*x,scale*y) for x,y in kab]
        fields=dict(diagonal=str(c),general=str(g),kl_cap=str(cap),use_klcurve=True)
        for terminal in ([False,True] if i==a.steps else [False]):
            name='kluniform' if terminal else 'klstep'+str(first+i)
            menu=ns|{('klplus',f) for f in fs} if terminal else ns
            s=build('kl',menu,c,curve,g,kcap=cap)
            p=StaticSolver(s,float(c),np.asarray(curve,float),float(g));e=recover(p,s.m.primary(),c,curve,g,name);e.update(fields)
            v=F(e['bound']);print(name,float(v),len(e['weights']),flush=True)
            if v<b or terminal or i==a.steps:out.append(e)
            b=min(b,v)
    d['reported']={k:str(round_up(v,10**7)) for k,v in conclusions({e['id']:F(e['bound']) for e in out}).items()}
    pack(d);put(a.output,d)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--input',required=True);a.add_argument('--output',required=True);a.add_argument('--steps',type=int,default=10);a.add_argument('--menu',nargs='*',default=[]);tighten(a.parse_args())
