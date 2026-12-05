"""Close the weighted rank-two and corank-two code grids under column increments and cyclic moves."""
from base import *
from r5_cert import orth
from itertools import combinations_with_replacement
from functools import lru_cache

def run(a):
    prev=simplemenus();mode=a.mode;pf=load(D/'short5_profile.json');ab=dirs(pf);c=F('4.05');g=F('4.57');one,two=F('4.94'),F('5.27')
    menu=prev[mode]|readmenus(mode,[D/f'minor_{mode}.json',D/f'channel_{mode}.json',D/'short5_support.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g,one,two,c)
    @lru_cache(None)
    def dual(w,n):return orth(w,n)
    for count,(i,j,k) in enumerate(combinations_with_replacement(range(a.max+1),3)):
        n=i+j+k
        if n<2 or n>a.max or (n>a.full and j>4):continue
        sizes=(i,j,k);offset=0;groups=[]
        for t in sizes:
            groups.append(((1<<t)-1)<<offset);offset+=t
        A,B,C=groups;full=(1<<n)-1
        W=space((A^C,B^C))
        if not W:continue
        for direction,w in [('delete',W),('contract',dual(W,n))]:
            if not w:continue
            bits=supp(w)
            s.push(('pos',w)) if not s.m.ref else None
            for b in groups:
                if not b:continue
                q=next(indices(b));qbit=1<<q
                for other in groups:
                    ts=tuple(indices(other&~qbit))
                    if not ts:continue
                    for mask in ({(full^qbit)^(1<<ts[0]),(full^qbit)&~other, (b&~qbit)} if b!=other else {(full^qbit)^(1<<ts[0]),full&~b}):
                        try:s.push(('column_gain',w,direction,mask&bits,q))
                        except AssertionError:pass
                for mask in (b,full^b):s.push(('minor',w,mask&bits))
        if len(W)!=2:continue
        z=dual(W,n)
        for side in ('primal','dual'):
            if side=='primal':
                bottom=();forms=W
            else:
                bottom=z
                # Choose a unit pair spanning the quotient.
                h=next(1<<l for l in range(n) if reduce(1<<l,bottom))
                h1=join(bottom,h)
                q=next(1<<l for l in range(n) if reduce(1<<l,h1))
                forms=(h,q)
            aa,bb=forms
            for b,v in ((aa,bb),(bb,aa),(aa^bb,aa)):
                mid=join(bottom,b);f=flag(mid,v)
                s.branch(('cyc',mid,v,bottom))
                s.inverse(('match',f,f))
                s.push(('sub',join(bottom,v),join(bottom,v^b)))
                for shift in (0,b):
                    for tag in ('cond','revcond'):s.push((tag,mid,v,bottom,shift))
                for shift in (0,*f[0][:3]):
                    if mode=='kl':
                        s.push(('klupper',f,f[1]^shift))
                        for l in list(indices(f[1]^shift))[:2]:s.push(('klflag',f,f[0],l,shift))
                    else:s.push(('direct',f,f[1]^shift))
                blocks=parts(f[0])+[1<<l for l in indices(f[1]&~supp(f[0]))]
                for cut in [*blocks[:4],*groups]:
                    if not f[1]&cut or not f[1]&~cut or any(r&cut and r&~cut for r in f[0]):continue
                    f1=(tuple(r for r in f[0] if r&cut), f[1]&cut);f2=(tuple(r for r in f[0] if r&~cut), f[1]&~cut)
                    for left,right in ((f1,f2),(f2,f1)):
                        for tag in ('conv','revconv'):s.push((tag,left,right))
        if count%400==0:print(count,len(s.base),len(s.brs),flush=True)
    print('geoms',len(s.base),len(s.invs),len(s.brs),flush=True)
    sub=[ab[j] for j in [0,5,10,14,18,21,24,28,30,32,34,36,38,39,41,43,46,47]]
    p=StaticSolver(s,float(c),np.asarray(sub,float),float(g));keep=set()
    for i in ([None] if mode!='inner' else [30,39,20,45,12,35,3]):
        norm=s.m.primary() if i is None else lin((ab[i][0],xx),(ab[i][1],ss))
        v,_,sol=p.solve(norm);keep|=geoms(p,sol);print(i,v,len(keep),flush=True);store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--mode',default='outer');p.add_argument('--max',type=int,default=32);p.add_argument('--full',type=int,default=20)
    p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--output',required=True)
    run(p.parse_args())
