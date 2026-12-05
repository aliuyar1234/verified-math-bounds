"""Rescale complete parallel and series classes in a marked KL posterior and its self-convolution."""
from base import *
from minors import extract
from r5_cert import orth
from collections import defaultdict
def decode(C):
    a=next((x for x in C if x&1),None)
    if a is None:return
    W=space(tuple((x^(a if x&1 else 0))>>1 for x in C))
    v=reduce(a>>1,W)
    if v:return flag(W,v)
def run(a):
    d=load(D/'fixedfour_profile.json');ab=dirs(d);c=F('3.9999');g=F('4.532');mode='kl'
    menu=simplemenus()[mode]|readmenus(mode,[D/'mapstar_menu.json',D/'lattice_kl.json',D/'star_kl.json',D/'grid_kl.json',*a.menu])
    menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g);p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));_,_,sol=p.solve(s.m.primary());weights=Counter();reps={}
    for n,z in active(p,sol):
        for f in extract(n):
            f=compress(f);key=code_key(space(tuple(t<<1 for t in f[0])+((f[1]<<1|1),)),s.m.special)
            reps[key]=f;weights[key]+=z
    protected={}
    def stat(f):
        w,v=f;s.inverse(('match',f,f));s.push(('klpos',f))
        vals=vectors(w) if len(w)<=4 else (0,*w)
        for t in sorted(vals,key=lambda t:(v^t).bit_count())[:3]:
            s.push(('klupper',f,v^t))
            for i in list(indices(v^t))[:2]:s.push(('klflag',f,w,i,t))
    def bridge(f,h):
        w,v=f;z,u=h;W=space(w+z+(v^u,))
        if not reduce(v,W):return
        for a,b in ((f,h),(h,f)):s.push(('bridge',a,b))
        s.push(('sub',join(w,v),join(z,u)))
    def conv(f,h):
        off=64;h=shifted(h,off)
        return flag(space(f[0]+h[0]),f[1]^h[1])
    for it,(key,wt) in enumerate(weights.most_common(a.flags)):
        f=reps[key];n=widths(f)+1;w,v=f
        Z=space(tuple(t<<1 for t in w)+((v<<1|1),))
        for dual,C in [(False,Z),(True,orth(Z,n))]:
            if len(C)>9:continue
            groups=defaultdict(list)
            for i in range(1,n):groups[sum(1<<j for j,t in enumerate(C) if t>>i&1)].append(i)
            for ty,sites in sorted(groups.items(),key=lambda z:-len(z[1]))[:2]:
                if not ty:continue
                other=[j for j in range(n) if j not in sites];m=len(other)
                if m>18:continue
                core=tuple(remap(t,tuple(other)) for t in C);sig=(dual,core,ty)
                if sig in protected:continue
                protected[sig]=True;chain=[]
                for k in range(1,min(48-m,a.length)+1):
                    block=((1<<k)-1)<<m;E=space(tuple(t|(block if ty>>j&1 else 0) for j,t in enumerate(core)))
                    h=decode(orth(E,m+k) if dual else E)
                    if not h:continue
                    stat(h)
                    for orig in chain[-2:]:
                        bridge(orig,h)
                        bridge(conv(orig,orig),conv(h,orig))
                        bridge(conv(orig,h),conv(h,h))
                    chain.append(h)
        if it%10==0:print(it,len(protected),len(s.base),len(s.invs),flush=True)
    s.invs=[entry for entry in s.invs if not(entry[0][0]=='match' and not entry[0][1][0] and entry[0][1][1].bit_count()==1)]
    p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));v,_,sol=p.solve(s.m.primary());keep=geoms(p,sol)
    print(v,len(keep),flush=True);store('marked_grid.json',{'kl':sorted(keep,key=repr)})
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--flags',type=int,default=38);a.add_argument('--length',type=int,default=24);a.add_argument('--menu',nargs='*',default=[]);run(a.parse_args())
