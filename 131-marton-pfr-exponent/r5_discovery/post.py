"""Finite two-reference transfers using only earlier certified upper bounds."""
from base import *
def post(a):
    d=load(a.input);ab=dirs(d);out=d['identities'];res={e['id']:F(e['bound']) for e in out}
    c=round_up(res['outer'],10**6);g=round_up(res['genboot'],10**6)
    prev=simplemenus()
    menus={}
    for mode in ('gen','one','two','kl','symrec','tworec'):
        menus[mode]=prev[mode]|readmenus(mode,a.menu)
        if mode=='kl':
            menus[mode]={n for n in menus[mode] if not n[0].startswith('klself_') and n[0]!='klplus'}
    def solve(mode,tag,extra):
        fields=dict(diagonal=str(c),general=str(g),**extra)
        s=build(mode,menus[mode],c,ab,g,F(extra['reference_cap']) if 'reference_cap' in extra else None,F(extra['pair_cap']) if 'pair_cap' in extra else None)
        p=StaticSolver(s,float(c),np.asarray(ab,float),float(g))
        e=recover(p,s.m.primary(),c,ab,g,tag);e.update(fields)
        out.append(e);print(tag,float(F(e['bound'])),len(e['weights']),flush=True)
        return F(e['bound'])
    g=min(g,round_up(solve('gen','gen',{}),10**6))
    v1=solve('one','one',{});v2=solve('two','two',{});solve('kl','kl',{})
    for i in range(a.steps):
        fields=dict(reference_cap=str(round_up(v1,10**6)),pair_cap=str(round_up(v2,10**6)))
        w1=solve('symrec','symstep'+str(i),fields)
        fields['reference_cap']=str(round_up(min(w1,v1),10**6))
        w2=solve('tworec','twostep'+str(i),fields)
        if min(v1,w1)==v1 and min(v2,w2)==v2:break
        v1=min(v1,w1);v2=min(v2,w2)
        if i%3==0:put(a.output,d)
    put(a.output,d)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--input',required=True);p.add_argument('--output',required=True);p.add_argument('--steps',type=int,default=10)
    p.add_argument('--menu',nargs='*',default=[]);post(p.parse_args())
