"""Price every orientation and all adjoining posterior comparisons of a cyclic quotient."""
from base import *
from minors import extract
def layers(s,n,ab,c,g):
    t,w,v,k=n
    b=next(r for r in w if reduce(r,k));isU=t in ('ucyc','anycyc')
    for u,z in ((v,b),(b,v),(v^b,b)):
        W=join(k,u);output=z
        s.branch(('anycyc' if isU else 'cyc',W,output,k))
        for sh in (0,u):
            for tag in ('cond','revcond'):
                if isU:s.push(('u'+tag,W,output,k,sh))
                elif s.mode in ('outer','inner','kl','gen'):s.push((tag,W,output,k,sh))
                elif s.mode=='symrec':
                    nm=('tr_'+tag,W,output,k,sh);s.base.append((nm,s.m.row(nm,c,ab,g)))
                else:
                    for side in ('X','Y'):
                        nm=('qbound',side,tag,W,output,k,sh);s.base.append((nm,s.m.row(nm,c,ab,g)))
        s.push(('usub' if isU else 'sub',join(k,z),join(k,z^u)))
        if not isU:
            f=flag(W,output);s.inverse(('match',f,f))
            if s.mode in ('symrec','tworec'):s.branch(('proxycyc',W,output,k))
def run(a):
    prev=simplemenus();mode=a.mode;d=load(D/'short5_profile.json');ab=dirs(d);c=F('4.044');g=F('4.57');one,two=F('4.92'),F('5.255')
    menu=prev[mode]|readmenus(mode,[D/f'minor_{mode}.json',D/f'channel_{mode}.json',D/'short5_support.json',D/f'overlap_{mode}.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g,one,two,c)
    shapes=set(n for n,_,_,_ in s.brs if n[0] in ('cyc','ucyc','anycyc'))
    for n in shapes:layers(s,n,ab,c,g)
    print('geoms',len(s.base),len(s.invs),len(s.brs),flush=True)
    p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));keep=set()
    for i in ([None] if mode!='inner' else [30,39,20,45,12,35,3]):
        norm=s.m.primary() if i is None else lin((ab[i][0],xx),(ab[i][1],ss))
        v,_,sol=p.solve(norm);keep|=geoms(p,sol);print(i,v,len(keep),flush=True);store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--mode',default='outer');p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--output',required=True)
    run(p.parse_args())
