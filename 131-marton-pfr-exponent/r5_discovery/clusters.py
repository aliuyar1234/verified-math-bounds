"""Explore two independent root labels with two posterior copies under each label."""
from base import *
from itertools import product, permutations
from functools import lru_cache
from r5_cert import paired_blocks
maps=[]
for swap,sa,sb,fa,fb in product(range(2),range(2),range(2),range(4),range(4)):
    vals=[]
    for v in range(64):
        out=0
        for j in range(2):
            u=(v>>(3*j))&7;c=u&1;a=(u>>1)&1;b=u>>2
            perm=(sa,sb)[j];fl=(fa,fb)[j]
            c^=((a&(fl&1))^(b&(fl>>1)))
            leaf=(c | (a if not perm else b)<<1 | (b if not perm else a)<<2)
            out|=leaf<<(3*(j^swap))
        vals.append(out)
    maps.append(vals)
@lru_cache(None)
def key(w,v=None):
    vals=[]
    for m in maps:
        z=space(tuple(m[x] for x in w))
        vals.append(z if v is None else (z,reduce(m[v],z)))
    return min(vals)
class Cluster(Diagram):
    @lru_cache(None)
    def PH(self,w):
        w=space(tuple(w))
        if not w:return {}
        if all(not(r&7) or not(r&56) for r in w):
            return add(self.U(tuple(r for r in w if r&7)), self.U(tuple(r>>3 for r in w if r&56)))
        return self.var(('clH',key(w)))
    @lru_cache(None)
    def PR(self,w,v):
        w=space(tuple(w));v=reduce(v,w);assert v
        if all(not(r&7) or not(r&56) for r in w):
            if v<8:return self.RU(tuple(r for r in w if r<8),v)
            if not v&7:return self.RU(tuple(r>>3 for r in w if r&56),v>>3)
        return self.var(('clR',key(w,v)))
    def row(self,n,c,ab,g=None):
        if n[0]=='pmatch':
            f=(tuple(n[1][0]),n[1][1]);assert (supp(f[0])|f[1])<8
            f2=shifted(f,3);base=space(f[0]+f2[0]);d=diff(self.ph(base,f[1]^f2[1]),self.ph(*f))
            return lin((c,d),(1,self.pcost(f)),(-1,goal))
        return super().row(n,c,ab,g)
def run():
    d=load(D/'short5_profile.json');ab=dirs(d);c=F(d['c']);g=F(d['general_trial'])
    s=old.Search.empty('inner');s.m=Cluster('inner')
    for n in simplemenus()['inner']|readmenus('inner',[D/'short5_support.json']):
        if n[0] in ('pmatch','pmix','pcyc','pconv','psub','pcond','prevcond','prevconv'):continue
        register(s,n)
    # First enumerate the full local one-label three-axis flag lattice.
    local=old.spaces(3,('0','1','2'))
    fs=set()
    for t in local:
        for w,v in hyperplanes(t):
            fs.add((w,v));s.inverse(('pmatch',(w,v)))
    # Four-axis intervals after exposing independently selected labels or local forms.
    outer=old.spaces(4,('0','1','2','3'))
    for i,(l,r) in enumerate([(0,0),(1,1),(2,2),(1,2),(2,1),(3,3),(6,6),(6,1),(1,6),(6,2),(2,6)]):
        def quotient(x):
            if x==0:return [(1,2),(2,4),(1,6)]
            rest=[z for z in range(1,8) if reduce(z,space((x,)))==z]
            return [(rest[0],rest[1])]
        for aa,bb in quotient(l):
            for dd,ee in quotient(r):
                base=space(tuple(i for i in [l,r<<3] if i));coords=(aa,bb,dd<<3,ee<<3)
                def lift(x):return sum(coords[j] for j in indices(x))
                @lru_cache(None)
                def W(z):return space(base+tuple(map(lift,z)))
                for t in outer:
                    pls=list(hyperplanes(t))
                    for (w,_),(u,_) in combinations(pls,2):s.push(('psub',W(w),W(u)))
                    for w,v in pls:
                        for k,b in hyperplanes(w):
                            ww=W(w);vv=lift(v);kk=W(k);s.branch(('pcyc',ww,vv,kk))
                            for sh in (0,b):
                                for tag in ('pcond','prevcond'):s.push((tag,ww,vv,kk,lift(sh)))
        print(i,len(s.base),len(s.brs),flush=True)
    for f in fs:
        for gg in fs:
            h=shifted(gg,3);w=space(f[0]+h[0]);v=f[1]^h[1];r=s.m.ph(w,v)
            d=lin((1,r),(-F(1,2),s.m.ph(*f)),(-F(1,2),s.m.ph(*h)))
            n=('clgeneral',f,h);row=lin((g,d),(F(1,2),s.m.pcost(f)),(F(1,2),s.m.pcost(h)),(-1,goal))
            s.base.append((n,row))
    p=StaticSolver(s,float(c),np.asarray(ab[::2],float),float(g));keep=set()
    for j in (30,39,20,45,12,35,3):
        v,_,sol=p.solve(lin((ab[j][0],xx),(ab[j][1],ss)));keep|=geoms(p,sol)
        special=[n for n in keep if n[0] in ('pmatch','psub','pcyc','clgeneral','pcond','prevcond')]
        print('direction',j,v,'cluster rows',len(special),flush=True);store('cluster_support.json',{'inner':sorted(keep,key=repr)})
if __name__=='__main__':run()
