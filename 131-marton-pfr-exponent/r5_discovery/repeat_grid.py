"""Close complete one-dimensional and mixed column-increment chains in the most heavily used code classes."""
from base import *
from r5_cert import orth
from collections import defaultdict
def run(a):
    pf=load(D/'shortkl_profile.json');ab=dirs(pf);c=F('4');g=F('4.5688');mode=a.mode
    menu=simplemenus()[mode]|readmenus(mode,[D/'terminal_menu.json',D/'shortkl_support.json',D/'lattice_kl.json',D/'lattice_inner.json',D/'lattice_outer.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g);p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));weights=Counter();rep={}
    for j in ([32,39] if mode=='inner' else [None]):
        _,_,sol=p.solve(s.m.primary() if j is None else lin((ab[j][0],xx),(ab[j][1],ss)))
        for n,wt in active(p,sol):
            oldH=s.m.H
            def H(w):
                w=space(tuple(w))
                for part in parts(w):
                    axes=tuple(indices(part));z=space(tuple(remap(x,axes) for x in w if x&part))
                    if len(axes)<2:continue
                    key=code_key(z,s.m.colors);rep[key]=z;weights[key]+=wt
                return oldH(w)
            s.m.h.cache_clear();s.m.H=H;s.m.row(n,c,ab,g);s.m.H=oldH
    seen=set()
    for kk,(key,wt) in enumerate(weights.most_common(a.codes)):
        z=rep[key];dim=supp(z).bit_length()
        for direction,C in [('delete',z),('contract',orth(z,dim))]:
            if len(C)>8:continue
            groups=defaultdict(list)
            for i in range(dim):groups[sum(1<<j for j,t in enumerate(C) if t>>i&1)].append(i)
            for ty,sites in sorted(groups.items(),key=lambda z:-len(z[1]))[:2]:
                if not ty:continue
                other=[x for x in range(dim) if x not in sites];m=len(other)
                if m>20:continue
                core=tuple(remap(t,tuple(other)) for t in C)
                signature=(direction,core,ty)
                if signature in seen:continue
                seen.add(signature)
                for k in range(2,min(a.width-m,a.length)+1):
                    block=((1<<k)-1)<<m
                    Z=space(tuple(t|(block if ty>>j&1 else 0) for j,t in enumerate(core)))
                    w=Z if direction=='delete' else orth(Z,m+k)
                    full=supp(w);q=m+k-1;b=1<<q
                    if not(b&full):continue
                    mask=full^b
                    # Exact monotonicity and diminishing gains in each repeated type and across other types.
                    s.push(('minor',w,b if direction=='delete' else mask))
                    for i in [m+k-2,*range(min(m,5))]:
                        if not ((1<<i)&mask):continue
                        try:s.push(('column_gain',w,direction,mask^(1<<i),q))
                        except AssertionError:pass
                    if direction=='contract' and len(w)>1:
                        K=intersection(w,tuple(1<<i for i in reversed(tuple(indices(mask)))))
                        K2=intersection(w,tuple(1<<i for i in reversed(tuple(indices(full^(b>>1))))))
                        s.push(('sub',K,K2))
        if kk%40==0:print(kk,'types',len(seen),'rows',len(s.base),flush=True)
    s.invs=[entry for entry in s.invs if not(entry[0][0]=='match' and not entry[0][1][0] and entry[0][1][1].bit_count()==1)]
    p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));keep=set()
    for j in ([30,39,20,45,12,35,3] if mode=='inner' else [None]):
        v,_,sol=p.solve(s.m.primary() if j is None else lin((ab[j][0],xx),(ab[j][1],ss)));keep|=geoms(p,sol)
        print(j,v,len(keep),flush=True);store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--mode',default='kl');a.add_argument('--codes',type=int,default=80);a.add_argument('--width',type=int,default=45);a.add_argument('--length',type=int,default=32)
    a.add_argument('--menu',nargs='*',default=[]);a.add_argument('--output',default='grid_kl.json');run(a.parse_args())
