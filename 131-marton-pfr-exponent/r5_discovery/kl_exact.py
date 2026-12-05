"""Recover the independently contracting KL branches and compare the universal and uniform terminal caps."""
from base import *
from math import lcm

def pack(d):
    for e in d['identities']:
        if 'weight_denominator' in e:continue
        weights=[F(w) for n,w in e['weights']]
        den=lcm(*(x.denominator for x in weights))
        e['weights']=[[n,str(x.numerator*(den//x.denominator))] for (n,_),x in zip(e['weights'],weights)]
        e['weight_denominator']=str(den)
    d['weight_format']='positive integer numerator / per-identity weight_denominator'

def finish(a):
    d=load(a.input);k=load(a.profile);names=load(a.support);b0=F(k['c']);d['kl_trial']=str(b0);d['kl_curve']=k['curve']
    base=dirs(d);ab=dirs(k);g=F(a.general);out=d['identities'];c=round_up(F(out[0]['bound']),10**6)
    start=0
    if a.cached:
        saved=load(a.cached)
        assert saved['c']==k['c'] and k['curve'][:len(saved['curve'])]==saved['curve'] and F(saved['general'])==g
        out.extend(saved['identities']);start=len(saved['curve'])
    if start<len(ab):
        s=build('inner',{freeze(n) for n in names['inner']},b0,ab,g)
        lp=StaticSolver(s,float(b0),np.asarray(ab,float),float(g))
        for j in range(start,len(ab)):
            aa,bb=ab[j]
            e=recover(lp,lin((aa,xx),(bb,ss)),b0,ab,g,'klbranch'+str(j),j)
            e['general']=str(g);assert F(e['bound'])<1;out.append(e)
            print(e['id'],float(F(e['bound'])),flush=True)
    b=min(F(e['bound']) for e in out if e['id'] in ('outer','kl'))
    ns=simplemenus()['kl']|{freeze(n) for n in names['kl']}|readmenus('kl',a.menu)
    ns={n for n in ns if n[0]!='klplus'}
    ns|={('klself_'+n[0],*n[1:]) for n in ns if n[0] in ('match','mix','ensemble')}
    fs=set()
    from minors import extract
    for n in ns:
        for f in extract(n):
            fs.add(flag(*f))
    for i in range(a.steps+1):
        cap=round_up(b,10**7);scale=max(F(1),cap/b0)
        allpoints=base+[(scale*x,scale*y) for x,y in ab]
        fields=dict(diagonal=str(c),general=str(g),kl_cap=str(cap),use_klcurve=True)
        for terminal in ([False,True] if i==a.steps else [False]):
            menu=ns|{('klplus',f) for f in fs} if terminal else ns
            tag='kluniform' if terminal else 'klstep'+str(i)
            s=build('kl',menu,c,allpoints,g,kcap=cap)
            p=StaticSolver(s,float(c),np.asarray(allpoints,float),float(g))
            e=recover(p,s.m.primary(),c,allpoints,g,tag);e.update(fields)
            value=F(e['bound']);print(tag,float(value),len(e['weights']),flush=True)
            if value<b or terminal or i==a.steps:out.append(e)
            b=min(b,value)
    vals={e['id']:F(e['bound']) for e in out}
    d['reported']={k:str(round_up(v,10**7)) for k,v in conclusions(vals).items()}
    pack(d);put(a.output,d)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    for key in ('input','profile','support','output','general'):a.add_argument('--'+key,required=True)
    a.add_argument('--cached');a.add_argument('--steps',type=int,default=5);a.add_argument('--menu',nargs='*',default=[]);finish(a.parse_args())
