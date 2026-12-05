"""Price KL reference transport across incomparable coarsenings of a common observed space."""
from lattice5 import *
from itertools import combinations
def run(a):
    pf=load(D/'shortkl_profile.json');ab=dirs(pf);c=F('4');g=F('4.5688')
    menu=simplemenus()['kl']|readmenus('kl',[D/'terminal_menu.json',D/'shortkl_support.json',D/'lattice_kl.json',D/'fresh.json',*a.menu])
    menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build('kl',menu,c,ab,g);p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));_,_,sol=p.solve(s.m.primary())
    reps={};weights=Counter()
    for n,z in active(p,sol):
        for f in extract(n):
            f=compress(f);key=code_key(space(tuple(t<<1 for t in f[0])+((f[1]<<1|1),)),s.m.special)
            reps[key]=f;weights[key]+=z
    for it,(key,wt) in enumerate(weights.most_common(a.flags)):
        f=reps[key];w,v=f;n=widths(f)+1
        if n>40:continue
        axis=tuple(range(n));bits=[1<<j for j in axis];raw=bits+[x|y for x,y in combinations(bits,2)]
        if n<=8:raw+=list(range(1,1<<n))
        unique=sorted({reduce(r,w) for r in raw if reduce(r,join(w,v))},key=lambda r:(r.bit_count(),r))
        highs=list(dict.fromkeys([join(w,r) for r in unique[:a.ext]]))
        for L in highs:
            hys=genplanes(L,3);shifts=sorted(vectors(L) if len(L)<=6 else (0,*L),key=lambda q:((q^v).bit_count(),q))
            for K,b in hys:
                for sh in shifts[:a.shifts]:
                    z=flag(K,v^sh)
                    # Under L the target and comparison differ by the known shift.
                    B=space(w+z[0]+(v^z[1],))
                    if not reduce(v,B):continue
                    s.push(('bridge',f,z));s.push(('bridge',z,f))
                    for shift in (0,*z[0][:2]):
                        u=z[1]^shift
                        for j in list(indices(u))[:2]:s.push(('klflag',z,z[0],j,shift))
                    s.inverse(('match',z,z))
                    if len(K)<=4:
                        for k1,t in genplanes(K,0)[:2]:s.branch(('cyc',K,v^sh,k1))
                s.push(('sub',L,join(K,v)))
        if it%20==0:print(it,len(s.base),len(s.invs),len(s.brs),flush=True)
    s.invs=[entry for entry in s.invs if not(entry[0][0]=='match' and not entry[0][1][0] and entry[0][1][1].bit_count()==1)]
    p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));v,_,sol=p.solve(s.m.primary());keep=geoms(p,sol)
    print(v,len(keep),Counter(n[0] for n in keep),flush=True);store('klbridge.json',{'kl':sorted(keep,key=repr)})
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--flags',type=int,default=80);a.add_argument('--ext',type=int,default=10);a.add_argument('--shifts',type=int,default=5)
    a.add_argument('--menu',nargs='*',default=[]);run(a.parse_args())
