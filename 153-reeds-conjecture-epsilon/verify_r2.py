#!/usr/bin/env python3
"""Round 2 certificates. Python 3.10+ and the local Round 1 verifier."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm, comb, factorial
import verify_r1 as r
from verify_r1 import require

def freeze(k):
    return tuple(tuple(v) if isinstance(v,list) else v for v in k)

KEYS=sorted({freeze(k) for rows in r.WITNESSES.values() for k,_ in rows if k[0] in ('h','q')})
BASES=[([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 16, 17, 19, 20, 21, 22, 28, 29, 33, 34, 36, 37, 43, 44, 45, 52, 54, 66, 72, 73, 85, 96, 98, 104, 105, 109, 112, 114, 115, 118, 119, 122, 123, 124, 132, 139, 143, 149, 151, 154, 155, 156], [10, 11, 15, 17, 22, 25, 28, 34, 38, 40, 43, 53, 57, 69, 75, 79, 81, 84, 93, 97, 100, 115, 118, 121, 139, 140, 144, 148, 150, 155, 158, 162, 164, 167, 171, 176, 177, 179, 183, 198, 202, 206, 214, 221, 236, 249, 257, 264, 271, 276, 282, 288, 292, 293]), ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 19, 22, 26, 36, 37, 39, 43, 45, 52, 54, 55, 62, 63, 66, 71, 82, 85, 88, 89, 90, 98, 101, 104, 105, 109, 112, 116, 118, 119, 120, 124, 127, 132, 137, 143, 146, 150, 152, 154, 155, 156], [2, 5, 10, 13, 16, 18, 22, 23, 38, 41, 48, 52, 53, 65, 69, 75, 81, 84, 86, 88, 90, 100, 106, 118, 124, 125, 129, 138, 139, 151, 154, 158, 162, 163, 164, 165, 175, 179, 183, 201, 204, 209, 214, 225, 226, 229, 235, 236, 239, 257, 265, 267, 271, 278, 284, 292, 293])]

def solve_exact(mat,b):
    """Integer-preserving Bareiss elimination, followed by Fraction substitution."""
    n=len(mat)
    a=[]
    for row,y in zip(mat,b):
        rr=[*map(F,row),F(y)]
        mul=lcm(*(x.denominator for x in rr))
        nums=[int(x*mul) for x in rr]
        div=gcd(*nums) or 1
        a.append([x//div for x in nums])
    prev=1
    for i in range(n-1):
        p=next(j for j in range(i,n) if a[j][i])
        a[p],a[i]=a[i],a[p]
        pivot=a[i][i]
        for j in range(i+1,n):
            left=a[j][i]
            a[j][i+1:]=[(pivot*y-left*x)//prev for x,y in zip(a[i][i+1:],a[j][i+1:])]
            a[j][i]=0
        prev=pivot
    ans=[F(0)]*n
    for i in reversed(range(n)):
        ans[i]=F(a[i][-1]-sum(a[i][j]*ans[j] for j in range(i+1,n)),a[i][i])
    require(all(sum(c*v for c,v in zip(row,ans))==target for row,target in zip(mat,b)),'exact system')
    return ans

def r1_diagnostic(raw,den,groups,verbose=False):
    for alpha,(support,active) in zip((F(1),F(245,256)),BASES):
        rows=[]
        for key in KEYS:
            coeff=[]
            for n,rep,t in raw:
                if key[0]=='q':
                    x=F(t[key],10000*n)
                else:
                    _,m,rt,ss,j=key
                    x=(t['y',key]-F(j,20)*t['x',key]+r.cost(j,alpha,alpha)*t['cond',m,rt])/n
                coeff.append(x)
            rows.append(coeff+[F(0)])
        for name in ('g1','g2'):
            rows.append([-F(t[name],den*n) for n,rep,t in raw]+[F(1)])
        rows.append([F(1)]*156+[F(0)])
        M=[[rows[j][i] for i in support] for j in active]
        primal=solve_exact(M,[int(j==len(rows)-1) for j in active])
        dual=solve_exact(list(zip(*M)),[int(i==156) for i in support])
        require(min(primal)>=0 and min(d for j,d in zip(active,dual) if j+1<len(rows))>=0,'basis signs')
        p=dict(zip(support,primal))
        slacks=[sum(row[i]*v for i,v in p.items()) for row in rows]
        require(min(slacks[:-1])>=0 and slacks[-1]==1,'primal feasible')
        require(all(sum(rows[j][i]*v for j,v in zip(active,dual))<=int(i==156) for i in range(157)),'dual feasible')
        require(dual[active.index(len(rows)-1)]==p[156],'exact strong duality')
        stats=defaultdict(F)
        for i,v in p.items():
            if not v or i==156:continue
            cnt=Counter()
            for mask in groups[i]:
                def adj(x,y):return bool(mask&r.BIT[min(x,y),max(x,y)])
                for k in (2,3,4,5,6):
                    if all(adj(x,y) for x,y in combinations(range(k),2)):cnt['K'+str(k)]+=1
                cnt['B']+=adj(0,1) and not adj(0,2) and not adj(1,2)
                cnt['I']+=all(adj(x,y) for x,y in combinations(range(3),2)) and not any(adj(i,3) for i in range(3))
                cnt['P3']+=adj(0,1) and adj(0,2) and not adj(1,2)
            for name,total in cnt.items():stats[name]+=v*F(total,len(groups[i]))
        tight=Counter(k[0] for k,slack in zip(KEYS,slacks) if not slack)
        print('R1 primal',alpha,'opt',r.decimal_down(p[156],12),'positive',sum(v>0 for i,v in p.items() if i!=156),'tight',dict(tight),'offer slacks',[r.decimal_down(s,10) for s in slacks[-3:-1]],flush=True)
        print('moments',{k:r.decimal_down(v,10) for k,v in sorted(stats.items())},'conditional b,h3',r.decimal_down(stats['B']/stats['K2']),r.decimal_down(stats['I']/stats['K3']),flush=True)
        cluster_masks={0,1,35,36,615,616,5871,5872,5905,32767}
        mass=sum(v for i,v in p.items() if i<156 and raw[i][1] in cluster_masks)
        print('ten cluster types mass',r.decimal_down(mass,10),'nonzero masks',[raw[i][1] for i in sorted(p) if i<156 and p[i]],flush=True)
        if verbose:
            print('nonzero (mask, probability)',[(raw[i][1],str(p[i])) for i in sorted(p) if i<156 and p[i]])
            print('tight row ids',[j for j,s in enumerate(slacks[:-1]) if not s])
            print('row ids and slacks',[(j,k,str(s)) for j,(k,s) in enumerate(zip(KEYS,slacks))])


def hermite(nodes,func):
    """func(x,k) is the order-k derivative; interpolate at repeated nodes."""
    mat=[]; y=[]; seen=Counter()
    for x in nodes:
        k=seen[x];seen[x]+=1
        mat.append([F(factorial(i),factorial(i-k))*x**(i-k) if i>=k else F(0) for i in range(len(nodes))])
        y.append(func(x,k))
    return solve_exact(mat,y)

@lru_cache(None)
def offer_terms(a,b,c):
    """a and b are the interior triple and quartet interpolation nodes; c sets the pair node."""
    f=lambda x,k:F(factorial(k+1),(1-x)**(k+2))
    two=hermite([F(0),c,c,F(3,4),F(3,4)],lambda x,k:F(factorial(k),2**k*(1-x/2)**(k+1)))
    three=hermite([F(0),a,a,F(2,3)],f)
    def fourfun(x,k):
        factors=[F(1,2),F(2,3),F(3,4)]
        val=1
        for v in factors:val/=1-v*x
        return val if not k else val*sum(v/(1-v*x) for v in factors)
    four=hermite([F(0),b,b],fourfun)
    d=defaultdict(F)
    for i,coef in enumerate(two):d[2,('B',)*i]+=coef/2
    for m,coef in enumerate(three):
        for i in range(m+1):
            d[3,('B',)*i+('Y',)*(m-i)]-=coef/F(6*(m+1)*2**i*3**(m-i))
    for j,coef in enumerate(four):d[4,('U',)*j]+=coef/F(30*6**j)
    d[6,()]+=F(1,840)
    return d

def affine_integral(f,g,a,b):
    return f*(b-a)+g*(b*b-a*a)/2

def inverse_integral(v,e,w):
    """Integral of the lesser of the three-piece inverse and the quartet inverse."""
    cap=max(e/3+w,e/2+3*w/4)
    alt_inter=(e+cap)*F(8,5); alt_slope=F(4,5)
    cuts=[0,min(v,2*w),min(v,6*w),v]
    val=0
    for low,high,inter,sl in zip(cuts,cuts[1:],[2*e+w,2*e+3*w/2,2*e+3*w/5],[F(1),F(3,4),F(9,10)]):
        if high==low:continue
        pos=(alt_inter-inter)/(sl-alt_slope)
        local=[low]+([pos] if low<pos<high else [])+[high]
        for x,y in zip(local,local[1:]):
            m=(x+y)/2
            c,k=(inter,sl) if inter+sl*m<=alt_inter+alt_slope*m else (alt_inter,alt_slope)
            val+=affine_integral(c,k,x,y)
    return val

OFFER_NODES=[(30,50,45),(35,50,50),(25,40,40),(20,30,30),(10,15,20),(40,60,55),(45,70,65),(32,55,50)]
def split_credit(e,rho,la,lb):
    p=rho/(1+rho)
    den=0
    for pi,lam in ((p,la),(1-p,lb)):
        z=min(1,(1-lam)/pi)+lam/(2*pi)
        den+=1/z
    beta=1-1/den
    h=min(1,e/beta) if beta>0 else 1
    return e*h-beta*h*h/2

@lru_cache(None)
def hcost(j,lo,hi,z):
    v=F(j,20);w=1-lo;e=z*hi
    kp=max(2*z*a*v+(v*v+(1-a)**2)/2 for a in (lo,hi))
    harmonic=2*e*v+e*w+(v-2*(e-w)/3)**2/2
    return min(kp,inverse_integral(v,e,w),harmonic)

class Coefficients:
    def __init__(self,groups,raw,den):
        self.groups=groups
        self.raw=raw
        self.den=den
        self.sizes=list(map(len,groups))
        self.orbits=[0]*32768
        for i,g in enumerate(groups):
            for m in g:self.orbits[m]=i
        self.edges={k:[int(bool(m&b)) for m in range(32768)] for k,b in r.BIT.items()}
    def edge(self,i,j):
        return self.edges[min(i,j),max(i,j)]
    @lru_cache(None)
    def labelled(self,t,rt):
        bits=[r.BIT[i,j] for i,j in combinations(range(t),2)]
        return [(m,self.orbits[m]) for m in range(32768) if r.encode(m,bits)==rt]
    @lru_cache(None)
    def table(self,t,rt):
        n=1<<t; m0=self.edge(t,t+1)
        out=[defaultdict(lambda:[0,0]) for _ in self.groups]
        for m,g in self.labelled(t,rt):
            a=sum(self.edge(i,t)[m]<<i for i in range(t))
            b=sum(self.edge(i,t+1)[m]<<i for i in range(t))
            entry=out[g][a,b];entry[0]+=1;entry[1]+=m0[m]
        return out
    @lru_cache(None)
    def sets(self,t,rt,ss):
        out=[]
        for n,ent in zip(self.sizes,self.table(t,rt)):
            R=X=AA=BB=Y=HAA=HBB=HAB=0
            for (i,j),(c,q) in ent.items():
                a=(ss>>i)&1;b=(ss>>j)&1; h=c-q
                R+=c;X+=a*c;AA+=a*b*c;BB+=(1-a)*(1-b)*c;Y+=a*b*q
                HAA+=a*b*h;HBB+=(1-a)*(1-b)*h;HAB+=a*(1-b)*h
            out.append(tuple(F(x,n) for x in (R,X,AA,BB,Y,HAA,HBB,HAB)))
        return out
    @lru_cache(None)
    def degrees(self,scale,flip):
        out=[[0]*8 for g in self.groups]
        den=scale**4
        for m,g in enumerate(self.orbits):
            def mark(i,j,k):
                d=self.edge(i,j)[m];f=self.edge(i,k)[m]
                x=scale**2-100*scale*(d+f)+10000*d*f
                return scale**2-x if flip else x
            x=mark(0,2,3);y=mark(1,4,5)
            xx=scale**2-x;yy=scale**2-y
            ee=self.edge(0,1)[m]; hh=1-ee
            vals=(den,x*scale**2,x*y,xx*yy,x*y*ee,x*y*hh,xx*yy*hh,x*yy*hh)
            for i,v in enumerate(vals):out[g][i]+=v
        return [tuple(F(x,n*den) for x in row) for n,row in zip(self.sizes,out)]
    @lru_cache(None)
    def flags(self,t,side):
        codes=[r.square_code(m,t,side) for m in range(32768)]
        idx={v:i for i,v in enumerate(sorted(set(codes)))}
        return [idx[u] for u in codes]
    @lru_cache(None)
    def term(self,k,fs):
        tot=[0]*156
        for m,g in self.labelled(k,(1<<comb(k,2))-1):
            val=1
            for v,f in enumerate(fs,k):
                missing=sum(1-self.edge(i,v)[m] for i in range(k))
                if f=='B':val*=int(self.edge(0,v)[m]+self.edge(1,v)[m]==0)
                elif f=='Y':val*=max(0,missing-1)
                elif f=='U':val*=comb(missing,2)
                else:raise ValueError(f)
            tot[g]+=val
        return [F(v,n) for v,n in zip(tot,self.sizes)]
    @lru_cache(None)
    def spec(self,key):
        """Return parameter-free base, anchor coefficient, w coefficient and cost ID."""
        typ=key[0];zero=[F(0)]*156
        if typ.startswith('g'):
            n=int(typ[1:])
            if n<=2:
                return ([F(tt[typ],self.den*size)+v/840 for (size,rep,tt),v in zip(self.raw,self.term(6,()))],zero,zero,('0',))
            terms=offer_terms(*(F(i,100) for i in OFFER_NODES[n-3]))
            cols=[(w,self.term(k,fs)) for (k,fs),w in terms.items()]
            return ([sum(w*vv[i] for w,vv in cols) for i in range(156)],zero,zero,('0',))
        if typ in ('q','Q'):
            _,t,rt,vec=key;unit=100 if typ=='q' else 1000
            L=self.flags(t,0);R=self.flags(t,1)
            require(len(vec)==max(L)+1,'square vector dimension')
            tot=[0]*156
            for m,g in self.labelled(t,rt):tot[g]+=vec[L[m]]*vec[R[m]]
            return ([F(s,n*unit**2) for s,n in zip(tot,self.sizes)],zero,zero,('0',))
        if typ=='s':
            _,t,rt,s=key
            vals=self.sets(t,rt,(1<<(1<<t))-1)
            return ([Y-F(s,100)*R for R,X,AA,BB,Y,HA,HB,HC in vals],zero,zero,('0',))
        if typ.startswith('d'):
            _,scale,flip,*tail=key;require(scale>=50 and flip in (0,1),'degree selector domain')
            vals=self.degrees(scale,flip);typ=typ[1:]
        else:
            _,t,rt,ss,*tail=key
            require(0<=ss<1<<(1<<t),'pattern set domain')
            vals=self.sets(t,rt,ss)
        R,X,AA,BB,Y,HA,HB,HC=map(list,zip(*vals))
        if typ=='h':
            j=tail[0]; v=F(j,20)
            return [y-v*x for x,y in zip(X,Y)],R,zero,('h',j)
        if typ in ('j','u'):
            rho=F(tail[0],100);require(rho>0,'palette ratio')
            la,lb=(0,0) if typ=='j' else tail[1:]
            require(la in (0,1) and lb in (0,1),'list-cost interpolation')
            ca=1/rho-(1+1/rho)*la;cb=rho-(1+rho)*lb
            base=[ca*ha/2+cb*hb/2-hab+la*(1+1/rho)*aa/4+lb*(1+rho)*bb/4
                  for ha,hb,hab,aa,bb in zip(HA,HB,HC,AA,BB)]
            wcol=[(la*(1+1/rho)*x+lb*(1+rho)*(rr-x))/2 for x,rr in zip(X,R)]
            return base,R,wcol,(typ,*tail)
        raise ValueError(key)

@lru_cache(None)
def rowcost(key,lo,hi,z):
    tag=key[0];w=1-lo;e=z*hi
    if tag=='0':return F(0)
    if tag=='h':return hcost(key[1],lo,hi,z)
    if tag=='j':return e*(1-e)
    if tag=='u':
        _,k,la,lb=key
        return e-split_credit(e,F(k,100),la,lb)
    raise ValueError(tag)

def certificate(ws,lo,hi,z,coef):
    scale=10**10
    total=0;vals=[F(0)]*156
    for key,mult in ws:
        key=freeze(key)
        require(isinstance(mult,int) and mult>=0,'dual multiplier')
        base,anchor,wcol,tag=coef.spec(key)
        obj=key[0].startswith('g')
        if obj:total+=mult
        mul=F(mult if obj else -mult,scale);c=rowcost(tag,lo,hi,z);w=1-lo
        for i in range(156):vals[i]+=mul*(base[i]+c*anchor[i]+w*wcol[i])
    require(total==scale,'objective mixture sums to one')
    require(all(isinstance(x,F) for x in vals),'rational orbit coefficients')
    return min(vals)

def verify_witnesses(coef):
    import base64,json,zlib
    zs,ks,intervals,generic=json.loads(zlib.decompress(base64.b85decode(DATA)))
    z=F(zs)
    def rows(ws):return [(ks[i],v) for i,v in ws]
    last=F(intervals[0][0]);start=last;margins=[]
    require(start in (F(3,5),F(2,3)), 'small-alpha boundary')
    for a,b,ws in intervals:
        lo,hi=F(a),F(b); require(lo==last and lo<hi,'continuous closed interval cover')
        bound=certificate(rows(ws),lo,hi,z,coef);margin=bound-z*hi
        require(margin>F(1,1000000),f'uncovered interval {a}..{b}: {margin}')
        margins.append((margin,lo,hi))
        last=hi
    require(last==1 and r.g_lower(r.sigma(start,z,'DP'))/start>z+F(1,1000),'low alpha')
    print('Reed',z,'intervals',len(intervals),'least margin and interval',min(margins),flush=True)
    for s,ws in generic:
        bound=certificate(rows(ws),0,1,0,coef)
        print('sparse threshold',s,'exact',bound,'saving',r.decimal_down(bound,10),flush=True)
        require(bound>({28:F('0.1300975'),50:F('0.218108')}[s]),'sparse threshold witness')

def truncated_moments(H, threshold):
    """Exact ordered exponential integrals up to a uniform-priority cutoff."""
    n=len(H)
    private=[n-r.bit_count() for r in H]
    @lru_cache(None)
    def rate(mask):
        union=0;cnt=0
        for i in range(n):
            if mask>>i&1:union|=H[i];cnt+=private[i]
        return union.bit_count()+cnt+mask.bit_count()
    @lru_cache(None)
    def chains(mask):
        if not mask:return {():1}
        if any(H[i]&mask for i in range(n) if mask>>i&1):return {}
        counts=Counter()
        for i in range(n):
            if mask>>i&1:
                for c,k in chains(mask^(1<<i)).items():counts[c+(rate(mask),)]+=k
        return counts
    @lru_cache(None)
    def integral(rates):
        rates=(0,)+rates
        total=F(0)
        for t in rates:
            den=1
            for u in rates:
                if u!=t:den*=u-t
            total+=F((1-threshold)**t,den)
        return total
    mm=[F(0)]*(max(7,n)+1)
    K=[0]*len(mm)
    for mask in range(1<<n):
        ch=chains(mask)
        if ch:K[mask.bit_count()]+=1
        mm[mask.bit_count()]+=sum(k*integral(c) for c,k in ch.items())
    return mm,K

def fifth_checks(H,mm):
    n=len(H)
    if n<5:return
    q=r.complement(H);npatterns=0
    @lru_cache(None)
    def leading(mask):
        if not mask:return F(1)
        vs=[i for i in range(n) if mask>>i&1]
        union=0;priv=0
        for i in vs:union|=H[i];priv+=n-H[i].bit_count()
        return F(n,union.bit_count()+priv)*sum(leading(mask^(1<<i)) for i in vs)
    for vs in combinations(range(n),4):
        if any(H[i]>>j&1 for i,j in combinations(vs,2)):continue
        comp=(1<<n)-1;U=0
        for i in vs:comp&=q[i];U|=H[i]
        for x in range(n):
            if comp>>x&1:npatterns+=(U&q[x]).bit_count()
    require(mm[4]-5*mm[5]>=F(npatterns,(n+1)**4*n*n),'finite fifth extension improvement')
    for vs in combinations(range(n),5):
        mk=sum(1<<i for i in vs)
        if any(H[i]&mk for i in vs):continue
        upper=F(sum(factorial((adj&mk).bit_count()) for adj in H),n)
        require(leading(mk)<=upper,'one-sample fifth upper envelope')

def offer_stress():
    from random import Random
    families=[]
    for n in range(1,6):
        es=list(combinations(range(n),2))
        for mask in range(1<<len(es)):
            h=[0]*n
            for j,(u,v) in enumerate(es):
                if mask>>j&1:h[u]|=1<<v;h[v]|=1<<u
            families.append(h)
    rng=Random(153)
    sch=r.schlafli()
    structured=[r.graph(30,lambda i,j:i%5!=j%5),r.graph(15,lambda i,j:(j//3-i//3)%5 in (1,4)),r.graph(10,lambda i,j:(j//2-i//2)%5 in (0,1,4)),sch,r.graph(54,lambda i,j:sch[i//2]&(1<<(j//2))),r.complement(sch)]
    structured.extend(r.graph(24,lambda i,j:rng.randrange(10)<p) for p in (1,3,7,9))
    for h in structured:
        v=rng.randrange(len(h));nbr=[x for x in range(len(h)) if h[v]>>x&1]
        for pool in (list(range(len(h))),nbr):
            if pool:families.append(r.induced(h,sorted(rng.sample(pool,min(8,len(pool))))))
    for g in r.orbit_partition():
        mask=g[0];families.append(r.graph(6,lambda i,j:bool(mask&r.BIT[i,j])))
    for n in (7,8,10):families.append([0]*n)
    for H in families:
        n=len(H);mm,ks=truncated_moments(H,F(1));p0=sum((-1)**i*v for i,v in enumerate(mm))
        require(all((i+1)*mm[i+1]<=mm[i] for i in range(len(mm)-1)),'extension domination')
        require(p0>=1-mm[1]+mm[2]-mm[3]+mm[4]-mm[5]+F(6,7)*mm[6],'seventh Bonferroni')
        fifth_checks(H,mm)
        for verts in combinations(range(n),3):
            if any(H[i]>>j&1 for i,j in combinations(verts,2)):continue
            bridges=[F((H[i]&H[j]).bit_count(),n) for i,j in combinations(verts,2)]
            common=H[verts[0]]&H[verts[1]]&H[verts[2]]
            y=(sum(bridges)-F(common.bit_count(),n))/3
            for aa in {a for a,b,c in OFFER_NODES}:
                a=F(aa,100);poly=triple_poly(a)
                for b in bridges:
                    x=b/2
                    upper=sum(v*sum(x**i*y**(k-i) for i in range(k+1))/(k+1) for k,v in enumerate(poly))
                    require(upper*(1-x)*(1-y)>=1,'Hermite triple')
        for verts in combinations(range(n),4):
            if any(H[i]>>j&1 for i,j in combinations(verts,2)):continue
            b=sum(F((H[i]&H[j]).bit_count(),n) for i,j in combinations(verts,2))/6
            for aa,bb,cc in OFFER_NODES:
                dt=offer_terms(F(aa,100),F(bb,100),F(cc,100))
                quartet=30*sum(dt.get((4,('U',)*j),0)*(6*b)**j for j in range(3))
                require(quartet*(1-b/2)*(1-2*b/3)*(1-3*b/4)<=1,'quartet Hermite minorant')
        for i,j in combinations(range(n),2):
            if H[i]>>j&1:continue
            b=F((H[i]&H[j]).bit_count(),n)
            for aa,bb,cc in OFFER_NODES:
                dt=offer_terms(F(aa,100),F(bb,100),F(cc,100))
                pair=2*sum(dt.get((2,('B',)*j),0)*b**j for j in range(5))
                require(pair*(1-b/2)<=1,'pair Hermite minorant')
        prev=F(-1)
        for prob in sorted({min(F(g,n),F(1)) for g in (1,2,3,5)}|{F(1)}):
            cur=mm if prob==1 else truncated_moments(H,prob)[0]
            pzero=sum((-1)**j*v for j,v in enumerate(cur))
            saving=1-(1-pzero)/cur[1]
            require(cur[1]==F(n,n+1)*(1-(1-prob)**(n+1)) and saving>=prev,'finite activation')
            prev=saving
    print('offer, Hermite and activation stress graphs',len(families),flush=True)

@lru_cache(None)
def triple_poly(a):
    return hermite([F(0),a,a,F(2,3)],lambda x,k:F(factorial(k+1),(1-x)**(k+2)))

def packing_stress():
    from random import Random
    rng=Random(158)
    c5=r.graph(5,lambda i,j:(j-i)%5 in (1,4))
    cases=[(r.graph(6,lambda i,j:True),5),(c5,2),(r.graph(6,lambda i,j:j==5 or (j-i)%5 in (1,4)),3),
           (r.graph(10,lambda i,j:i//5!=j//5 or (j-i)%5 in (1,4)),5),(r.graph(15,lambda i,j:(j-i)%15 in (1,14)),2)]
    num=0
    for H,k in cases:
        r.check_critical(H,k)
        n=len(H);q=r.complement(H);omega=r.clique_number(H);E=max(x.bit_count() for x in H)+1-k
        @lru_cache(None)
        def om(mask):
            if not mask:return 0
            b=mask&-mask;rem=mask^b
            return max(om(rem),1+om(rem&q[b.bit_length()-1]))
        cl={j:[sum(1<<i for i in vs) for vs in combinations(range(n),j) if all(q[i]>>h&1 for i,h in combinations(vs,2))] for j in (3,4,5)}
        for mask in range(1,1<<n):
            size=mask.bit_count();kq=om(mask);num+=1
            if kq<4:require(5*size<=28*E+30*omega,'K4-free remainder')
            if kq<5:require(25*size<=302*E+285*omega,'K5-free remainder')
            rem=mask
            for j in (5,4,3):
                for block in cl[j]:
                    if block&rem==block:rem^=block
                require(om(rem)<j,'maximal packing')
            # Prefix matching proof of the harmonic list lemma.
            verts=[v for v in range(n) if mask>>v&1]
            weights={v:F(1+rng.randrange(15),16) for v in verts}
            unmatched=0;parts=[]
            for v in sorted(verts,key=weights.get,reverse=True):
                avail=unmatched&q[v]
                if avail:
                    b=avail&-avail;unmatched^=b;parts.append((v,b.bit_length()-1))
                else:unmatched|=1<<v
                require(unmatched.bit_count()<=omega,'independent unmatched prefix')
            parts.extend((v,) for v in verts if unmatched>>v&1)
            require(2*sum(max(weights[u] for u in block) for block in parts)<=sum(weights.values())+omega*max(weights.values()),'weighted pairing')
    print('critical induced subsets for packing and weighted pairing',num,flush=True)

def polynomial_signs():
    """Factorized Hermite error using exact coefficients on full domains."""
    def mult(a,b):
        out=[F(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):out[i+j]+=x*y
        return out
    def quotient(poly,nodes):
        for x in nodes:
            out=[F(0)]*(len(poly)-1);cur=poly[-1]
            for i in reversed(range(len(out))):
                out[i]=cur;cur=poly[i]+x*cur
            require(cur==0,'Hermite remainder factor')
            poly=out
        return poly
    for aa,bb,cc in OFFER_NODES:
        a,b,c=(F(v,100) for v in (aa,bb,cc))
        tt=offer_terms(a,b,c)
        pair=[2*tt.get((2,('B',)*i),0) for i in range(5)]
        d=mult(pair,[1,F(-1,2)]);d=[-x for x in d];d[0]+=1
        require(quotient(d,[0,c,c,F(3,4),F(3,4)])[0]>0,'pair remainder sign')
        d=mult(triple_poly(a),[1,-2,1]);d[0]-=1
        g=quotient(d,[0,a,a,F(2,3)])
        require(max(g[0],g[0]+F(2,3)*g[1])<=0,'triple remainder sign')
        quart=[30*tt.get((4,('U',)*j),0)*6**j for j in range(3)]
        for t in (F(1,2),F(2,3),F(3,4)):quart=mult(quart,[1,-t])
        quart=[-x for x in quart];quart[0]+=1
        g=quotient(quart,[0,b,b])
        # These are the degree-two Bernstein coefficients on [0,1].
        require(min(g[0],g[0]+g[1]/2,sum(g))>=0,'quartet remainder sign')
    require(F(15,49)<1 and F(1,4)>F(15,12*49),'continuous curve derivatives')
    require(F(1,3)+F(1,30)+F(1,840)==F(103,280),'endpoint')
    for h,t,gap in [(F(1,10**8),30,F(1,10**6)),(F(1,10**14),50,F(1,10**12))]:
        require(2*h/(1-h)+F(1,2**t)<gap,'transfer schedule')
    require((F(1,2)/(1+F(1,2)))**2==F(1,9) and (1/(1+F(1,2)))**2==F(4,9),'class retention example')

def multipartite_tests():
    from itertools import combinations_with_replacement
    from random import Random
    masks=[sum(1<<j for j in inds) for inds in combinations(range(5),3)]
    def hitting(part,palette):return all(v&palette for v in part)
    left=[];right=[]
    for part in combinations_with_replacement(masks,4):
        left.append(sum(1<<s for s in range(32) if hitting(part,s)))
        right.append(sum(1<<s for s in range(32) if hitting(part,31^s)))
    require(all(x&y for x in left for y in right),'K4,4 exhaustive five-colour lists')
    bad=(3,5,6,3)
    require(not any(hitting(bad,s) and hitting(bad,7^s) for s in range(8)),'K4,4 two-list obstruction')
    rng=Random(1534)
    for k in (3,4,5):
        number=(3*k)//2; ncol=number+3
        full=(1<<ncol)-1
        for trial in range(60):
            parts=[[sum(1<<i for i in rng.sample(range(ncol),number)) for v in range(4)] for j in range(k)]
            def search(j,avail):
                if j+1==k:return hitting(parts[j],avail)
                s=avail
                while s:
                    if hitting(parts[j],s) and search(j+1,avail^s):return True
                    s=(s-1)&avail
                return False
            require(search(0,full),'equal four-part list assignment')
    print('K4,4 list-pair checks',len(left)*len(right),'larger balanced multipartite tests',180,flush=True)

def main():
    import sys
    groups=r.orbit_partition()
    raw,den=r.enumerate_coefficients(r.WITNESSES)
    r1_diagnostic(raw,den,groups,'--diagnostic' in sys.argv)
    verify_witnesses(Coefficients(groups,raw,den))
    polynomial_signs()
    multipartite_tests()
    offer_stress()
    packing_stress()
    print('PASS')
# BEGIN CERTIFICATE DATA
DATA = (
    'c-nmZ$*wHBk|c=!%N@HT**Bk2<G`L3P!Bl^6!QN|MMP<CBv-t9?sn3+ys?H<Y9lK8U;iobf2A7!^ZBp;`p^H9|MTx-O=a`n|M`?p'
    '{`^-SpZJOO^DT2V!Cn(ylV0=l8vZ>Wjp_4WHk|9n{vY&GgMAl<zSgrpM!m%QbHD$-J+k%2|Kt1re|W!rb?U8uVta<-C-pk=d#HbE'
    't)Cd5ftJ_j0>=KY|9o&Q|MiXGQ@WjBWRqk0By>^<9AqbDeAv$1jz?!3XF=OPDGUyx?J@oHFXyfN*4jSBZeX`lvGemL#rdfnKWaB7'
    '+ULT@zJM?3lV9Hu?JJ7C*>0KrKiMxf9Q2}>T=QQe5jSG;UrWykCA&*_K6W3f{ZQl6`waUa4!@)DxF$R<`^uX1Fk-~F+P7I7{=M%U'
    'o@&h9uCJ?;24+RD+oeHkzRmAa49y;NVEfI}&T`r{mB>M~-%=~T{(t+!s<S4{qGzmsa?bdQ^gaumqFr<fn5?>{Z?=zrF_Qf%qs`ug'
    '!B})zrQuXDf?n8uxYcA&t%hgJ9z!d!4Ik5ti=R9iW>|aQU;Amhf#Xx`8Ca8sU2W<-8;#*=Gp13*bPDz%yak=yF<LQiFvgQ@|K2B&'
    '%PjWG;~BH>sk7O%sB20GPU+N>4Phk>JBQr2Dex_J5BNj|n%vtbrRgVwxs1*?tsXkr<~j!wuFl?^G-UnQehV{yMzH&*=ktHt8FKZv'
    '`u_D|)BlU9A7@f0HN1p~E959z+_>0+W=E{vsTm*SRF4{FFV4ANVdVALUoaWfNkc0w+Em79<Qy;j$-<eFhGx(g>n1mdt-(RGm}AFX'
    '40wmV6BmRw+hZtL!Wf~D7`$24mYdyJth!H{_QsO<^fAO)kV<;pLlZ-7LQa(Jwk3??J{7ikK&0YMKqz38y;!OV7hI_glpMSlyIqA%'
    'h1fJ|ZH|4LTklD)30@&CZ3*i{d<B-=@IC3h4pNV~Zqm5oapm}aALiS%9V5Pe!IoN@5T)h)(KJe|?_b3&$uT#d`RlW}^pUqyfw)im'
    '&tjR{WlTT4B}YcLXVYIRoWELpXgvs<gsr~M*xuHTYxuN~=l1mx^4+9qe}7f93E1BsG|3xH0>18=J(oIC=-cVzGApF-K9=fn+mcDB'
    'iT9QFujbHg^LYKLeR=2I*zQnlG4=fpl`(qSZg^etu57Y0VwLXGrpLBjgk4y(?O+}kYg^N-+xu)!T(|pw`**dN?b@^ntnaU-KGX8K'
    'ga~2&o`cvx^4#u{ZF=Fk`2YRf-vpuhK8-kY+OHrk)#03NE$<&qx%Fell(3(fCKkljwiL>o@qEr@%#ycfYG21`leU`_vWd6%O~S35'
    '<Cv*=jCropoYM15pI=Qq9G7K#Q#>zTGkP0qf!Ecx<)^v2DQ3m)$hM2Mfc0Isvkkx9^|{bmW4eV@yJmyV?X4e{#9O&9H@ijil0LkI'
    '@}43#Lw4!YO;F5vJ%u#eTVKKCnvlQmW%Q}7&wVM_Gv&nJCU2YjGw7eOuNFSz@=T-Gf+=O23nn~gT~FY@e|n&8?H||i3J;4k?FxMa'
    'yGxVmL>nN!74YBG=THCNHW&jnb{zhnO@B+U0^+WMM%xL$_|iJ~6S>-)fZEwz1-0EORj9{l>J6q#;@H~oRyS-qJd5)GdYK^5ECPO5'
    'ulUcew9+W4k3sQ&UX}s&wRN&fUeuajTQPO|jx&emSOfHf`0G%wvoGS#96L_LP8zDYx3U@L__rA)<F}9fl-dH-v<&Rmep77Y$1ys5'
    'E{U4E_I(Ucucvw+4wWC$VM6ar!}Vj^!@o9ymiPA~E5p@io9-VRqy5Y7+V&XV{lo7WeEv)NNLeolmO_Jqo`(Kmj-3N`e^SH$=fC%N'
    'Ed#JNs#NPGW0GJDNBEb0u7vyYq5a^|pu@RfCLbSF)CX`kDhwaL9TB!8l(cQSVN<Mg9=m@oqaPEbKueWoiO2Wu6c{}j8d#z=3GKw5'
    '#9Yl6ii5pjS2Y`^uPvlRiwe&hswDNw@1PoLTEo|#m)$&Ta>bM7%;AW&BmR2}zQ3NMZ^z+Y!uh>~pEXus<Rz?Fy_)6IXdCb^IIy#x'
    'dcp8+J5tEl;>>DH&9Yenb=A%*t4Y+4JNCcM`xR+t;*+K^Lrdl;T3ac*c(TVgPZb)L8Emb>*NiziXcXXSd7E$zkcOGh52`eJ5mrFq'
    ';-x_$6&rSL|F`L2FLB{>=H8y{sZ2bueQ$of?RoC0%LS3;o=EgSKpVyglzl!1sGG2<DqC!PwME*)919et@!!5@wib77^pJFNjU;MT'
    '^8@(=<pi@7H`YXl4NW{-Ty&y$2>u|puum#2OOBx#r}0#v``gLkHFM5KPN7dyBfo(?Yug(?bjehTB>FcJhtSx^^1n^n=r91rrh41$'
    'sE4wZOB;utW|xs~-w;jE4856pKW+!+pM7mt14Ff7dSHL*Y7?weh_`Rn7$<VsZb9x<i?p+$7B(Q(0>{{iS`o5};aj22Oz%{K0cq=O'
    '1U9q2x5YHlu7yG`FyU1XQy@UAJG7eJ-U;+M<ky>^tl5f<`;h&jt=2=cr2e*9fE6ye*Tcb%*7E)wN}1`jflRSV$K$%z74Bm_msN}9'
    '(eRc~Yr)jzmrz?LO!H~CPIuwX=Y~DQlnZ+UUg_GZ5C@R7MGe+zY?#Ur6J>e_t`oalIZ`x?eWz^_B#*<sv>Tb@cDoy_&~DS`twL6+'
    'c$<5w1df&MgWRmQM`vdAVRxAL#MIdD_gkVq9}TpIw~wAvC?=lByex&jZ>9DNIi6-mD?RNKlKa##xibXQZlB<NIq$#9$y|?zY-U%i'
    'rw77Mc$-`0H2l*tANJ*P48{LJu)+n$6EA8zWB?X(_d)m!@t2<IFa1#1&CkqK$Dw>DZ@+DBI&tYGo@d&BvhCTc!hG)8<2Z!cGlIL8'
    'Y^ra2cBEc2G@YS}+Kiq!tyDCI4i&8eQ5JEc*iYGk`_vvMomVz!O$;wRSc^QKE6}8%ZSP}SA#JpC(wQDxF26}A<+M-j@^U<F#X3$;'
    'Rqc5<yRn)|vuXF1UGZEb*kxMYeNylom@-q3wQ2J;?~<_EDxCXi+?y0;Fq~t%Fz9e|jQ6|jn$kSQYConv_k<R&rIhCR6zV+v955&I'
    'DI(yjiN}hwXCKcqnW3D!Q-X<oKKp*0G4JKi*m&km%kA>k!1*zDS$;fvJCPbL#UPzS6+Yq8uS-aO%)x&7Z*n;NdG?^<BW{1jIP8wE'
    'jE}~C8!H$VyZ0jOlJEcD$eBmXzJEl{en$G*Hel@ioIfvfDNomP(WAXY(Z}dtc7vVPDMLjX=?HVd>~23re>2~p$%eqF1g*K?1L1!#'
    '+8|RBZBd;9!bTbh@=MgrND8*l>^G?4*+cTQGgKAm&ZzcB_i7*}_r>wI6kX(()BZE3Ti3YP)b;!OiZVkyl`e(^Uw(hu3WJ2l!Q^68'
    '2u0?Kcd|*=^0IC-&n((K!@qB%HQ(F1Tl)e2S{YE?Tp%s{+;Hm*c~e4{^MA&tl~K!(E~HOWWP>7HZNfHWg7e>|v{62WBZ|mKQ3)SK'
    'FN2KfBHLQ03?myhqz~k|{3hsa*O150P5m=^8$*r}a)BWq-&UZJ!#UEpN-C!uW15)_e<r~uG~t1<%Barv1nnN$LoW=z_WtYGhE@>-'
    'W^9NNn<-OtwPt<U7JN-DSg_Pj<!rLksC4<XtN~~kiHo<!pYKK^sT@-u{_ePfrZ9|(0#?<>*xJda2`d3>ZUl80el4{3f<|GyhrXRI'
    'HtnyRA5n2^7%qtp!lF@hD%2PR#30k`x)?!%VIL<Au*Ok#OcmITJKlYUH<Kb<X<~XY<~P@<^%B?WfZduH7iMc8u88+_j~U~+<d!!T'
    'r`4SI9nThE*d%_1h$;P2*`Rig%V^m4_1d?co^ITFE&;4~tQcuP&}w*rX?&75j9lil9yIS8dvwylrsN=8o4a*h6{0C`&8%V>Q!~SZ'
    'p1aLE&LA2Tj9?ehHpQt@H%)uEIwgp_iWfWzlMDrsx=-cnw<q~!GbBV;i^r5k)vQqnw?Z%fx5t#ILmmF=*7AO@!@M3_-4!jGk|p#@'
    'Gd%1+nMM0WBRoEf554x5yq*Pml3s8)0nE|5ODo82$QbnGG&M61BWT0n&M*lHchZLe6*xvBQ2;B(Z@)84pTQ>6*k%ZthFQ;{7=8if'
    'pIbP+E$Ws%FglJPOg^<bxBGT|D9rwH(rQY<#WkXqbS<|Hv3XHa4u?iH+A)wL=izRx#c}IcGoK%YfuDEp1kAU2n5s37WBx?Q>ccjM'
    '9yT_^1sisxjuw3bgdI+6Wo946`oz9MrC@fNSra~A?GIfeluG^IZnnllakm-V;yJ5htA}?9dV)h0s&|0<fF+f(kE%n582qh>MKLr0'
    'P!gQp_7@vLvw0GrjEDS}J9qry`G`H(oZe%n_VLpUDDa%T?rg+Ps(bl`V`?}qftZP^F~Je2y=6#qZ=u|j2DcuD@Y=^I1M3;?vbofc'
    '`JZ~&q&FtXOe3E|0FJ!fC2)EiPspR&yH20-VGP;bH-)iY2GSn^;{aIIIJ_B$AraH*E`bLnpAO8^&j2VGmfsG!2$zSV&v-c~>=_=r'
    'TR)er-5zXj+cuf|JdNF)7%JVYn-<_M-1ePR4(Tm8#N&<p??<m5GJayz3nH}nZOH5}Kq3K56F62?z{c7TY;j3$-<k#HQS4`6ulu5v'
    '<cA_V<&8TPed$tg1r))9yshxs$|#A9=um)+U#Bpl+WzfYIj#zlw7F}0bxe;X<mn?HAr&)h7SuSO4uYVmT-JjLs7PlF<C0}v)p3Bo'
    'CjS32wBTKbq=_C^EOmWc+H1xxSP436dI(U_=*OAYw|$`)0Qxud;X(xwej_)$V4EWP;U;RP6$e`dy|Ce+VoAGdhUsOG<P9Yl%iI6R'
    'dKgh~jy5)5#4HknIdDKVwRSnfgK<P2P9YH|+&qz<b{nEMu5M>EP4nE9iA=>XGqB8-yF3-CCU_@W+><85=lgW9ZJ3!B3ANPQ6I7jl'
    'yGPE<n}PTa5nTUvmlW)Q9av)W>J(V{bW_PAd${H=K?EJLl}i)L^YR#(_A?K-$Y^u!JB8g$M%x(o^f+r`^cU)p2c{7<`ZA*KUJuhf'
    '(+81tpizHQzh(MR5nU_%7sF~8MoQP=YW26g1MbocWggEpz&`}-EwY7Y3$u}CCkEMpnt&}0T5^}RobWJPr-Z2*P28yR=Iop)o{^SY'
    '!)lrD+O{OSRr9UT24DjP)rQK7c{`}4@>X+<x41B7nHgRF(5IZSP66XIn=x@nZ91$uJhmd|Q;D+W2$@WcDAL4TzsS~skirDSc5ADZ'
    '&{q5Axs({2EC2SrA<uJf=rf-_f9k?Vpz62orOh&aPi2O(YqyZDAZ$f&=a{x}#jG|%52hxK>EaDw3k-E<jzLS0?)ahCr>u_L<Zz5}'
    '6ezQ|Jn3}i#yuXEv89e(ogX*Os+N8@GixcM?lv*R=iD`r5caK}zV3N^EX>P4JAR<EXL6ca9FHk%DqT7i-_qhStz#<fkXvRgwp0I~'
    'M`#ewu|aaSJ@QEG)b5)OP|^0KRH=lN137jEoKhcc4~dqM)1gk*iSKILW1D|yN1@d-B-+!7jO-;IU!OXhEp5jY0RD72>hqxukC}HZ'
    'KBivlu|xDzJ1)7l<8$z3Ut+#*mKGkZ8S1;1*k{-W<m^6hj-~InC6&$6#Yx)JI)+Rec}-^GwBVXQv?0dDVCl4>;Fw(K`8vWI(80e$'
    '>y!QkO)q3Zr&e1{^i74mQsythN$E`@ru~0#eQ)0G%@2O)w3w)|#?7BAAEV&+0m`gWO{j>4clV1w$uD~Q)4vqdv~XMz1DF8Eb3x+*'
    'OiSbv_yDmmHqhGTO{XKCchxmQ;OBANTw{;eaOG-Taf}MAN37@VHhY~Or7yjIBmX*$$p+Ycpt?atM3_OZ&{jvel+QwsBCI37rbJjp'
    'O?3g^<a|ZDvRwqEOUHS^z{agX$iuXd_UqU+_T}G%{;%zh_@Spm1-k873AxA{?N4HAN@7c4@(u<85u}4n?sG@d@L6?k>eMMpV;kf6'
    'w;P<hB&P%PfP9#ymVerVKY)?2l;!e5B7?WIe3G0q0ye;-1zp)22!)vLd4{v0l=lbU2=B@CE9<G4Mu%v|aBn#AO+zM5H~>|QJRZSw'
    '+;#@&vt0E_2^`;|Z~<F@c8JxY?_{V0XslvJfDpEox3#-dM~tV#u+Z0y$5NJ$A2J#vabXJKzM=A;9EeB=D@M>Bc59D&WS81@USja4'
    'gcfEl;Y`^QB&B?_<maE5m&Ut*G#52gNFkgV)X{4j{|*R(>nhprAm<ssZ)lVqd-jOLz)@Y~{Abz?qEVBWO-+uv`7Y^E*z=-@--QmT'
    'bhQu7Wjrl7Ofjf7C`Ai!uPN}?7tZiP6qPAdoSWA6^zTUGOW3Sw$qYH1pzIdD5)f%$Z*rp#$`HaV2~W0P=tDnL-araRFvY`Z`i0Un'
    's7og*{o5zn*rWQ~$?~?D|EY<<krFqJ;(ix>`ule=g5NJ^)Nk+px%rDjQt5LnoNdIIw5c&Zm0|M3X0<KTIoQO4g<6C>87>tzPaO<~'
    'dh0&9gfoPa%DnWnI^ya5KcN>6H8`Ezw%PQ)c>>H(KC~Fq<@Y=hCSLa4lDIs9K#st`+dwA(6P?h8w1<*-jW-fu)^?~nCG1xNUq2xt'
    'Z`o~vx*ob!yzm<%j#En;^F)WFJdYE2M|6KrY!A&47?w{>&7MR(urhh3zS}SWik)Ad+KwWmfBJH_)*8l%ezUtA>;7C50D}7}o3$OD'
    'X(nPaBMz^bcqWDFJgWMksxc5fW1ulJ(+|>Oc1FM2heE%f9>;LTU|PDA<rBuob4=w3=qT@M9AUGO4?H=d@=~tgYQ%2(bShE{fdD4f'
    '9!eNP$4J{;9h2?ET8~Y=L3$-Jo~d{t2EIC9q*24XXY>Kywjd|kYUx0Wbw`FFBa|7D6td8M=wO5M#J66?;gfcel(mah;j1eK+1g}1'
    'G-&z_m+vrRtHaB6K;U-zLs12gEt#aQu6i`$F%mS3r3TZV=~^n029$+Qw(~E_`U{`_{Ag|TE8TFk)0qVSA2uVZAJqfIj5!uH3x}TL'
    'gS{c%npvFaG!3JZM!)o47>vjcnCqGdW<aRQ6MXFViruT?jy8{WCB?nMxtI12vF?Knq58xpYK*=NK(XmnhZl^Xkq_eE6%ZT-!-v{b'
    '+ManZdOOTW69hBv9xZvsId$gh$p@b0aKbP<jIwuZ{+WBbkk-)aVOL<`Q1`plg$!N-Xf~X!Hff2ZY|3f0GaXFeVWxEWNZVqho#D2@'
    '-Ezwfu?bV>ZnCyGu7p=xsQ2y+cM*O9`w4^=Go9hk>p~@=O}$F3Ayfmo2h~%cl}(PUT<W__X4#RI1F^#+O+AWzfSE6dwTj*Vz<xDi'
    'I~drSC_s@iY+qfH6ssi73iz+>r*a0AXB?rbS<g__F8JUF3G<9Nk3LTbgLIAb7NRZBBX((8@~nUAZNZ^VrUq<F2svBKKcpKJswxxr'
    'Ba;o)BJ-W$8Ks^x6$L#SM=-nvQYz}i*7i_F?0t*Ia(XCr_Ke2blfE(-ay^5`(D(_x=$=o{v=%AzJ*z_m2RwI}H&CZTQ(Oevap6$p'
    '=5PQ?Y|YHWZDfL{#S7qn2*1ZswR@~fJbZQ~j(Q+g|IirI@nGR_s^h{OoN5tn_NaN&4bz;vX&h6$An7(k${8)?+l~lJis$3WcE9#_'
    '!4aD8Y=X<1ZyR*Du&~G7X9%bEe&~#*JoLD~?efyXW7;pzZ9Kv{w%^Zonxm%E)Oc!t;jvo(&z6{<c1Qu9XZu0=elXVr;E<EZkOziA'
    '&j%k`RxcsI_<1LdX%QD&EnUD!?2K<p2Dzoi$9+cH?6J!=7&q?vqw@kTNMTk7b-;dl0O5)*w1K|J`(5p~FyVvfwIC{t#<VECGJt6U'
    '`Jkd;^c0TZ$)=b|55Fx$EYuF9WzwjI@y-NgwMoPs!pC8d9TQ$Jei@*DfjpWC|A&Lk8zwpul!gJNKQ5Ho)6vmSk>f=8FQs&S6P<z%'
    '>hE$q<cFq%353eVg)y0^J^tZEWstZ`!Bf1&#V00rK`ELmLRDTJW<HgFJ90%VC;K#`WK8`Ary~21u8g)6$3@4Hvui|<)X4)kPn0`J'
    'u|B=0-%S5c(BzfR6)r67Q6Fx@)Jc%wKu0VZ=6s6DgsO95)cJ_*!U|!27imZ8<$fsnxHhJi!tqe6T2nR&<V|#FRPSI(S0zu1uBgj('
    'T5!rxq=t}gYajeEH~f(UmFqlnpunM0gqLG-Gu3wn@`ZEFK}xn=Q(|%^sg=+&hKgA))+J1(V=oS#B~6x;>6nBr3Ll~&6exx>b}%n;'
    'x%FYnAr<(ox6=SF=}<5Ic~F5t8-*Tb-WJEQQ`2zD*z)l-J|sIb+&MXfCe>ZPZP4}GTSESkL+e@}^T3cN8J$Q9zDp!kLK};0zVeKZ'
    'LOqsSIU^etE?c;)ssJbqRljLu9CCIVCy}XpyRJ>Wg_q4ImW8#3nglhMgY*hPeg($6;Td8Yq&=PjC1P-hmlHO1u=H_ho+cD%0%f*Z'
    'S`%|mW1W{nk(Q{`s)f&x1WNLpCQkz&JGwc-?`|KaA&d85g-6EqFh+bkWx4osocf?D4OMu+t}%4VJkqB3Ftlv{)-PvUhzb=?MUFG|'
    '$*71iVZgRLl@KU&3L7Yyjo}H7BucS=JJ6zseqx+!JaPl;7>Cyeip?24tRWs+bLpke`(2kF7~_$7_`+a4@Q-x5p`vYkXOQuLmnign'
    '`j<{9s&u~F0aQ*mTQ!CC_+ZT8%4LQ8*sm}g77TXxbbB+ep!}dw8IC}7+ue;b#?xtddfw8XIf=Eluzyu8IbV^~GR|`-2-F|X6|lf|'
    '?wNLtJ#lAOs0`u>11rG;a4BrkXyq&E%RZ0&@F8G>r%Nhz@6cNVV2}pUQ8obc)ondgs*#LZ0GT_5&+YL9ym1THOM#{SZ0Ja+ejnhk'
    'Xz?$cS`J(S;6f7VUTc#mpQ`P$FmVwWcwFU>A$(#3hxR#0oZNnGq2*FZFsEpsj7o25F3u}(S&$C^ZCaZdJoR1RG`}1qFV)Y=2clbs'
    '0OfM<n6wbc{kAbSP#>c`lHg#l1-lyfafnr^j>H<l<4S51h)m*jx=_D?W?4=(JnhdD-Gi$uK>I7t$&xH>mOlV~@p4R5kCH-9fuaFl'
    '4hasT57O+m=`sp&Vem|#f!oKf9eAQfXH+cX^gUg{l9u56IGK&&j5j&JJRJ|ape55&I^qU@(K^7}0|#rMpY_W<i3*?~Yp;%63e^b*'
    '*voXtMNtDVqY-m(?g=DzP36ETk_*l?(kVrdTpe+NR^=60ngE_?SDWcB2QVGF5MJ|)haPJRPVej6>hX|c>Bn8MHGl3tnO=`Q-j&SU'
    '%g0UEw;j&Hu&krx9q#&71Q}53N)Q*N=@HN*D~R6YJZ4H6&}|41ppE}_EZSqm{-2G6F<l_~oI<GQWQJtV45E&#WWhqMg+pkHG)>?N'
    'nwsy5i9%$`>6vJm?7%qyB+9=1T!|Jt(gw!m0jj5$ZH^N}I>EcNhg?RU7YSVs_3%?5uAMI*`GqC}aOeWGw|=GU#<|Btm6P!L_AOlU'
    'xLwCM0Q9_BCu;1t!WIrTK`h%lxu)g)oZ`WS0bJZ1XX2Cn+{I~u<iK6=sC5hZL45o`_b=%SjT@==D=&%GG!)oJ0%Ov4&^WAk0F4>$'
    'h5g3z5HvKHu}CBXEEpa;h8s2;5#lSF(1j`QVcQhLLOgxjT+pV4{!tI(U*Qbm_F22JgvS@=HD-qAR;yTsbr@Kh<dcEO=j)ervWtXt'
    'qbC|kls(wHN!^n?uNr>=p_21=P$aZ*1EvslLb!GXirjlr{1ExHb`x9~lEI+_p<_obyPNkNwt)ozxKi_wR`D~UHSJloriKJD2FsHH'
    'b0rhL`?`T0F^$N01+rfN3t6q^$9=q7h7fc4cbGNrq+(ATB{IH=iDtTnk_GGXHo6xFk65WznqJtb5IO!1Z_BAt#45Vr=p1m2cyS;%'
    '$G0V?h-wR;2HZko8b-P~zbG`ht3Dw@z{U_FbtNhdUliXomd@L>aPpPe0I>NW{}yi{^CJRXEIRG3{6J!3Jg!#N<E{!NhDI#xqJi|k'
    'J+@f$4*A5sUJsZzSzaTvHKwOV2T#}?8bi#@OmUpdRHg-5a$b>YW@?PumHRE;UW)ODmjbM61*cr(F(mLSHC_c<XpT(pQhqe!B2alS'
    'Q485hR#*fc-M$AJ>O3?u*(>=>M<N(vXVuKT)m>P=_o$!8xFI6F(D<gt9FD!B1oEmTllz9T#!6d6*)R}IBso#O0U{W*Ei%5PQ%oJ<'
    'o_b=Jx#`UlTMm?K6%QFxMHu1D;w5|jMIm!En<M=Q1X-HAVa$_b9g(^n57=_L!0eEpr0POsp3An&C6~%Vtg{D4Pj>GQxwJ{NhJ_1N'
    'Zwljuz~sLznRjgaEJlDo-g0zDIQ2KOO2h?>WIiV~{U#5mhk3<&g{VEw&mMG%jA(zAne6m=ba<ZnXTPXLKyp$~J}DR(SAyHcdom8>'
    'o&ub9(wmM?O%(wQLOK|jr;U}o1<nL(vdVE;`81pGrEV5~R<isNxn{cXpwUG>Yq(9S+=8um3wHTQTLIyCni)#8V%S7&Y<q4KtnwXp'
    'H7^aNjLVUfGEnDlg3~vH>hF`W?TQnzS-Xp<)_N&?^$cj0JVU-%cMjGTrg9LSxyg)C%lSA<xE^Pm@sP#2k9g!uU36IZ$v!_@N=7^K'
    '3xpyGCq%5pljz2V(v6l&GhM!_GLAgW)NXWr{A?V^t^5%(fdv|g3R)cc3?4Hf*|kU!oD>qBJmEA9lzAzYAgUPoVXv`C9|SE*b!j$D'
    'oGYm<fH**glX7Q6Rye)E##@jDiTF6thN5grC7V^FXzi=0wJ|ffdxvjB8kpEl<P|olcdD}RgfY%l33OO~F~)UX2ly-W?Rh|#bFJ-<'
    '`;6c`B|?6vN1?}#m8v-lS+LWJe2`JF@|O;U8DcLwV@y=IXLaCznj+eQNTs7LKP_QhFLb&{OM%70?LqvgFc*DwsIifYlHcAq37B@u'
    'M%5Npt%A2l5s^e#vn#^@$^+4z4@?Pwy7>^NOvcD2(L?)$qC?CRu!xqYFN=x%K{ZO2#XObMVU4|yd9_HZW6lRUi);TyfWf&)q#rx5'
    'y^)ZbeGD1)qG2kT(Y}&b+$IP?SQX_%V*3vGPeKl1Mh}nG^|bt<Qys-Zix?okPO4I+2!C0HfPOEGclgxCsi?Qh=}h{N)4e-9ePm6v'
    '>~YNO862c@LLOf!EBzxVv9E=FJ(|f?4wj9a>-LijD@{*v?JL(6JExLs=-I6+^#YJPy9<QQFi<$AE3#sn#Estcj5$+1`6EU;Gjm%Y'
    'uFy`b`<6#+Kw4Ru=rH@&ldQXU2;#3!@d!VsJ)%9x)K>M9q?UZJ4zqL)RCM?p3)5M(j`0Kla)eQdedZ%KT&c&DWO70jWPmr9dV??o'
    '3Y1}CGf;=0fw62;tCI4(YLK1$vy0tPN4<@3!xa0D`5AGel%xg&295&)5|0eF&$S=J-v-yg5fz(@(uysZEHM4MB70~HeD=fHQ$YqT'
    'comh?$^_nC#FP@tkui0-aQhL95u7=mKA#vbKktoFN5re%n&I)jK#<PqF6zfeeYcM%5o^3uRFk~(WN|?b+{G($R1#3&_$Jc}rJmWY'
    'E#(WOv{N7Tn^b}lI~?kYnbhHQJ_6)*rZ~se51>?!m;8b{{nl8dugAmJ-bOxRp{bl+OOqQ{NYjM$<;l0b?YyrxGfsX|GiJ`LQZv@V'
    'Nimhi8Fp;MwjE%z9!{0=;ycurok&LdvPf2+Nm}ynB)>q|)44Aw<9M7_1{@p(gn!hf#KjNg^5sH7Kw6tmTppAUQ;Z0}AX=U^bjDmB'
    'u<W43w<5G^kZf5PJ--uc%Hs}$9pj`E+_0UqV>=)#KK>o*5UihukQF3newxax$0;{r)b88*YQRLg$Ms-ek)#fIY9<|ehX_0o@WB#Q'
    'p`g`dQFEsgeV)Wq`0TOF>|<(nTs|yWfXVYgv(rG=Lz}!<hG+`4GvW~BBJFaYdi^d>ER1cbm_XNM)*^aRH8Jq=$}Zew59v@PfTdw>'
    'R;%Lf{xG?Sd09{kx-zh`@O%u-lqkGK7q4s=Z`_fMMt`onL};f&QCNbG%{R$^OgB?fhxwkRt}R%_qL@^$L*&8ONX2+W@wExvD^?A<'
    'R5WpuoH@n0jEd6^k_N^Jj-VZuc2ZFw_zQ|J@+hw6OXB-+9zHGq*7g|X#UL*XXFZAAGF(MaHW=^E@*Rn1i8p|@SMo&W>WnT^)ajFS'
    'B}J~K$)?75R=4WZ-RqPJ-&DAcQHALo3#fOelmhzLS;nD=%9x$#o$tz6c=5TFi!RAjuX$jc=>eGzbe?W(Vhb!BTESChs9`a?%Z?aY'
    '`noX!7+|Rf({SEF_@a7Of=W(Gsfq13nVNDTGgAkls?NTWVOUoT@ExQI5SGNS1cxCX+CfBdc$7%Bb&+3UC#!VcdRdfQ7Rg{x$26iU'
    'cNbF`yFV#svEv{*@z@{8GpevMCkG9Wj!HNld`OWUuf77P_J`R)3ao-DtrJ~Erjwnp&UC(dkiH;yMa3VzMSdI+Wl*-cTNG)|NuIIk'
    'IjM3{XRn%(d=$U`?~f8-XGH&IO`av5nb7IrRuQ7QUWAcxS6FhG7yWq4VVvQ;n8QVn(bBk?u<FR?SP2)y*olwNcNU+R?N6}xP7~(2'
    'atChw&60nT7kry%S2Me;!iXvlV3ky$<qvAEd_hSGqq-7BYfo3k<e(w2KZJTRa+V%00G1i1i<jfYj;y6alefrg&PdzG>s$WKJ`8lp'
    'd`ch@5=|Gpdon<gz`6WgWC<wCkrl0vcT{wK=x||m7J7Z&J&q6k`-5rtDHJ0DSaoVwS{o5aj0wWou^Puz<`WJ&=NZ$3bDd0{CQpWb'
    '3oB91cUWCbE~ShhA%38%g(B5})5dO!F|zK)ajKATZctWwXd1$sd14R!S6UHI57Xh`##}uvCDt4rw26b)poR97pE_1hi9C2p#iKDw'
    'cd55_YX`GDLEK3Pmx`2575NBmts)tjx++qGP>F?`gV*U%{mH=%?r-J~rpb#J38<I&5yi7Bi&8y~30Nfm#{%9HK*!L4$V3;x1VPe&'
    'jgbLCVOUPAvAF=iNA&H$)>fvS?}TEeKODgsgd2yvC&}ZNu-CJyaTQ@(sUnaEpeUzkieZhg1Cl!;Ah>%u$i+2;iOnQVt;M~Qs$g4P'
    '?O@4KPr&j#_E1!$EU7t?QEBu{Rb83Ohdl)l`(`zyuXP@eApmwFJ)Dpdp=b=r8XE;11lF@{{K}1TA4ZN<QOm>vl7o3Jt!S{3076&;'
    'vpk3d=9|YyVN-d(Oszk7J?71WA41P3*l1K|A*tTUj1{ST4|4r7w^<Si0%+ZxfsmQFT+>wE39j7lXm-8>21Aom8sh>pS<*<SOK%l<'
    'C$RakA$+uoELbR*&kyYH9x3~x4n0)a*IOlvesJ04hwUls*87zeR%hr}$e@vHl*roVd3(w!z-d+2a1ieWi;|K~n~c(LBfxWN5S=*E'
    'zZ1ATuWB^uOyBsH!619(YvD|9GI%Ip;ZqJGr-dW}dLT&sRXr*R6T$4p0U^jc=d6-rF6dQkhtDU2kD&fh$KqmdHl;n@Zl!i_!z4r9'
    '&SW64UN(?aOeaum#D4lx%Bx=IV?2aQcPHuqi#J8DI069&b|+?=N3D6{P+4bf(5z!qlh{F()v4B=!O2A%Z>j<+{iiB-rO}yuyf~2w'
    'FWo_8<4l?zTQs(BMFL;`yUX=j!k8CnTF>=L#cN`T_gV^_j864|enTFIUjXV1KRMY}qQcNsnqdX;wmvgWDGzqdMua*|91J}_t=R)Z'
    'WhRJ;APghvW&V8DFJc~T0Q1E!npLtaJ4l@o?^PZB$^60yGru+nRq@OcR)M2(>mArVjGmnX&mSuDZTHwxW>IhFm|mVFiJj?$)66)<'
    'Hky?F{q>evhLwCqOw1AU>_N1jyZkP=T>4)~%%kdfx+&;&uWHT2FxqwK5jO`lV|v0f(|Gy~^k!{7Lg+u5A=t#$L_rQxW<+=uI_S%7'
    'Qu~#>S&)On&=b{}Q(0t&6SeHN$}l=9&G#W$B9TNT63nZU7O!eiPKu@0F6?B%eIWE&(0PWpGW``?NFF;OgR9%60-IZhbQZ9#HHJ2Y'
    'UBiwnhc$Kudl1<FCE=|njAMZkU(MREaHt2U9)SBQx&Dg)8?{Zv7TZz49eE4%g)n-InL&O&?$3Z~Rq+qUg+9|;Na4c@Y3pO`tc~P3'
    'WgDDy>_LdS*u;GrYM~#q?37}X!^>Y#=a^CmG0N7&>%SxRaWY^7_kB6Hs9n(fVzk|n0xYcB)G!7s%u<$5kSu+D1^C=i*jY_>S3HM1'
    '8APKlC7d|0yeQz&;r&wR5Gu+l{RlQt?#TpBLFGAFwT5bVmGbZ_soF;NwXE{spPoFNO@Gk{UZH+C-GIB17)*O_^av)Tvo_UT!=mJV'
    'k*MCZKjgW{2VJ)rOqb<e4<2!)8qJH6GR=PMW57@!1?Ng>>0$((=~ChDl5RP+OCvleCsq9UDh5{Yb=UnkvcW)IwAB{NUI^%-nFNku'
    'S@bKJJiWX83t55F5e-T0aJ3+Gf!OpEAs1P7*)WdWV2x(VV0!K5(~>3ahP^6L`MV5cAlOCL_$z%&eE3uR77mN5%#W+c^G5hz9=rsz'
    'DjRwARkEFddfH>#5v2oT<Cq99z$wf*WMuwP8hSZH;{4&P?bu<~VnyVJ`|wHz_$Rx#ZVs$m^e7gU{zw)el0jt+sY8+zxyD72MvMzR'
    'leCtL)A*)(FzC?`V90?DA$`lRcRFPJ$jSs|262|1+XW}a*hoJ)`6#ro=5Z@?U-*emZX4tdaS$CQ$kAZvtOD^B_0l8)81@*Zh$<od'
    'JL-3qdF8R*wpM#sboWGf?2!xOfZY=bXZ*41*7i3gamP^#(sDtth|&;4tk@gM!8tN#yvT|#QyXPdnbJdhkxb@}dkh>Ss*HJ2_GL7@'
    '9jDCN*(BQ#0;&@_y+2Uq=h07-RGPXfro;%5Vot?XCrzvD+%O3@gmBuXQFO+x4bq87^SnPKp+M|scid=r7Cu&4!(OWdh6WVmN}{i+'
    'QFihbwIOA3r+?d{Az6v`@Pf-tkyP*`dCMuv(+&=}Wv6VWcup+0yaQ%`#Xo;e9RS4#Lo*^+nG!vtJEbJz7Qsp0iGdoPeW=PIG~OVx'
    '=ztuDg&R-ak~H(lP+!Zu_@Kd*a_(PnhsMhtN&w_gc`9@m8x;#>@Tyg-XJ3&AYq1b+mz6&*8tbM(C8un;6)44hRcg&Z0~{+&?grY9'
    'Q60JjSdU3gO0=}SAms`-C1wP~MI#cCt1FGQq_Xp>jtlmRdL;*WB_joUNowjyOzZG;e{gcM;L+3=xgD5p6THwmzy|mL5@KO$k5BX*'
    'xE!}h*5+L&^Ni9&!m9qN6FSb&jft;!U~T0C*iBR7ifUQ^I~0uFg73@tFGo7UWn`b_K~)|1<Z_=ipAeFeE?POoJB|=mtt0<YprM{+'
    '79gSpdvqkl@a2|0%S9rTQp(LbKE`+h0K~Xe=NqcQu!Q2ED({+Sc-rO_VVmc!Ca)sqt!kZ|sXxH3frI#q4s{eQemBHdWk+RBJ{-b`'
    '!Xk08+<pl{iV*f<1b5MX_j(-Q&z-1*Q;Q;q4&u5!WWSkY(9u!5wxfcltKdnkJT38{q<F<}R%P_=^wz6GYm|P+;&d&Mq;zVio8+U8'
    'K?zR*?d7w8MCjx^R=V`l!G`{=`5t)wK;7UV&|oN-oEQ!dB8xB#)ZTwEZOo_W8YPU_;m-1n$vnkBNHF_7i(4rD*hhk}wTxDy_wcq8'
    ';=E8nwBX5b<X~w!j<S<>hs{A-=P&g7ntIf!qQkQJrD;k>&WpvF!V0@|^!1Yn1@3Z!?+SAs;|wZ;@bGdJzJP}>Aaa(T$Cw3aVYGrk'
    '0mEvEPC!T31H^YHM;-vO<N`?D9Sr>kMP4|bLdCr7m2N}3{nI4j<ZXt#U*fv(7-vp2G`B;jT7}7wi6jbNqQGp8UbU$6Rl>K2c$K`G'
    'J02`~x|^2<3Jx$*%XD)cp$i&ny+9o7dh~F1inwkn9aDg)K*Pgb^_s1f);Edy7XfGDtRd2ZDK;@25v&$S;}Y2bu+NN2@-M~ZLQ-y|'
    'XADm7RA$#^qBt;!o4#53G_PyEgXMc-ja_dz9mlcOR`=2<^nZ53u6p{Rf?wFp(`#*-eRyXyfzg985lB@frGr3XxO^?cL#6PiFe<M1'
    'B(ZR*U~X00x0Er}o;YZSf!aUz$aq&B+A00Ks8Kxm2u&@xGL~jLE37@?iI<Dbfl+Em35nfn692?zB<@RuMIo>>oYj_`OjBc%pq!(4'
    'X&+ayTT(h;mlTi4+6@_Q;%j#7IPkN|CmSN=`~s)cyoC+FdqLCja1n(|@q+Khe%AJ|IT|m>#g2Jq)z;h31pMw1ydcHRDSRVw?XD^_'
    '{bPDq&Vh+6E(qkox4JHqghcr6Wy}^WjMLZWRlOo|_Mw%hIBB0+`3*%$%H@yR(*(cuU&ech&S18DCa}+n&{w_-Vi|Ct<y#|R%|jJF'
    'Bq;KUy1crA<gv3?oc8=^=7ji-TIi9d!<2ib-EUdFCLY3Hw0XAX-?(CVp-98Oh;~Exb>Q%y&N(O5NG_dU2YXXF5*7KZ7}p1v4{3u5'
    'YNO$bFpok3dJeGUN#53!VC4jQvFFplMU){vu<}?aZ!1$*^k~w8gbshuLx~pS%u-_=3+gcud_yI$m<x`xQxq_cP3S3eDiyCP^fs$C'
    '!|mUh(EIglh2jF&0SB3bi9z`0$>-@Q0GgJ|7k-K)f5TK~9zMCF+M1|8PUs{n+rmgqY9e!X$>W^71?32_IbB3g><|i*g(cN!B4Nt0'
    't$JZ}$2!VMMXn%Zq(;wBRlyUYUp}PUQywwW2U(FqHOJ$@1%UJ$B3k1rtw-`8f^CKmtHVjc@DL;i(GMWzV_|YKBxQ}({FK#ucwJc}'
    '_TYM*WyaH*B9A4BlH#HWAQ9d}E%~LuhHa2m3~Z^T=<PF3?1#)LTsID}rP{*Eg>nu|1y@>RA|)e7Wa^Cy-e3UKc&#20wuur<(cvvA'
    '<^%Es=Wt_`i8YM6I0Ep+O-#V$A&_)L1UJ5}G9en$?3p_;-Az*>RRa%A{uJ_5PwKSHfJ81d+opn<=)kBz$cIh^CgO`^(^k@1&TTIs'
    'Om3$U;#E`l3cZ`~PkSAL)Q>U_8{_3p()O3e&KRZA%uuPl%Xv&1dDY58MFF@#L{ABX9)fc%Ewb7Y!sZx9&hxk!b>*L#XUW=H|G+Uj'
    'izQ39XOhl)d4Qoo^<ZEZC+q(@LcH*V7+@1IINEYlog6zqp8OSuRfq7+j0f@6SC(gTfLJ1~5(Ms~hbYp-c|{C@sK^s-KqX=br+|nr'
    'gXvo-y|z;`GT0NtS!FJzkx!2h2!uNEew_Fr{@WqJ^YYfsx-$|2i4pqo^R^`3BVi#pHb+uAs@@6BbPx)e9X&3;*llQnhw*ZJj)lbe'
    'O<EBxVE%aRD@<c7NA9eNZFer*>@)<K87dHZk;0Dxx4j^ruX5|h*(2a}QptFI+TK4aE2(wj(VA1U*mp1qGd}FEBJ1hl()$)8%-8WM'
    'nQ9L~Z2svgxfU0gxBAvx4;MjGCS$rv%8C1QDo<E0kG}QAYqVgP;Vfan96(pyiUND>J|LxG&i&9vv6Bd5$|e)1BxTT9h2t_=<H{W-'
    'EYu_N(OqeZN~lvd)@Shf<~O99Z}Wtp<PnY%{u){-ym+}(HIf)X9e&7+ynG1r=KPwGLf%xEi=k8UERmxA;)m)_E?ZyJ%BuqlsZhTe'
    '?z4|>xcxf13*myeWV%=)115e>O|&}Msh*%dmPgYTQyg@ieS4SXKw^?4l!u2WvpBM&`>`-r$RzG0St`UzW~T$9O!o_td!t&EXT?-v'
    'g}BHTP7360Q~%QrTU9HD!O7t2WiFf5ZQH@+azmo+V7dF@Ac`W|Ii~nCn-0<BB$bK)kfGx4$b>CkU=eEl9%;A=-6B7+oYs6&+S9(j'
    '5=}&usz~yPsI6W$jDzSDq3+3g=%sHm#i+BBtg*oq_ua`dS~z8sSefywj9W4&rx+aIZYY2&Sz|({FqXk;Y^p2>YQnA|=+vWKY?r6j'
    'Qc61!L#-(!j3{7Q5Y;vv-o@pH9^s8-c@mdkr<g=(mMOx)B3k*q;Ot3qlbOtz|EOqmM_Bry71@I%L}POk#jLQSsvs|BcL9&NxlCtT'
    'V9XI^-=<8gLE2j_95N4aCFLDHl+sxxw)TAF%hf;JMdbPIr}LuZRIYTK(CTqFY>xEXfqP+lX%7V<nb{IGP1LbFOxaSDDEv&QujhbD'
    '<y7QcgRD|n4{uJLR~++|9Qf#kjBOrn!M_|qSMqXAVDmW=xoewe0ddq}uV*@{3GTg!*+qMZpnkkUu?pUeovt=?=jD`eQ==29P6Ezq'
    '4z6r_3(M42#pN3+stuY~@Cf1p`0nL->VhuL#a7egC{FEg@V9yK3Y47xAZeV+AecW2+}B}++08mo)qfEflqzKRo%6zqK8fXbJk}Js'
    'mX=8hTd5GIsR#ykYM~_dlq{PA<9I+lmD{Z8y7deuLDi(9N;ndS68+~B6pWo-Znlm`@gaUi>X#p^2w?|ar1Gc$@9r0W%4Ds&p5mky'
    'wH#hb5yWNt2;H=wRa11hWfS+TD#ERbN|2IAtv(IVdZBpkD*aqpi1O9aXH&wzBTPZ;6f-|2u@9>SlTG(w^ao*tdSxogIPG(0A2$Jf'
    'P^~mOj0k>S46-F4-c6>a;063OWTk<*&6=@H^By-i1hY`#Ulzrr6M-XybR}mBq}|n2Ob%yXg2#Kwe8PK^-l-a7J4$EuQss3)?oF3}'
    '$hK$kimox>yFsnTN@aq31}W;ekRg8v+no2Jlc~20<JaOv3^roF>sg$Yf5;Qj<{1%)=|)J5y00Ii3U?=Y8vV|)>!P)a^n%R~quDA-'
    'N0d?FbX5pSaj2r6(CZ8)Obt7cPWpH8P9IQb6^*N2Ixa=uj#<<&(uJkGlSp=MIzkz_p~6#^3l{j1z9&!Daf4~vix}>8)tvzny|$G)'
    'gd#9q4Kt6Kh0h#4g;$2iMCGzTe37WxcTQAWY<;`ehBWu(Kw!M^iwgi^3y@*dCJxkpXYlD(31T^vG?oJ9^)aN#G`B#77_KbDa0la}'
    'EDQ#RM_|4wM56HKc(y@S-R_vYPXOy<Tr`C7f`cIKF<yL+S*%(NQVu6w6EU8{J=j4J3GrVAl{ryIa4dp7DB_bkCGQN2<4l|8(`$d^'
    '6y;NAFoC;qs@UnCYc?-H?`|-Nq4uEn%kwIKRq9c1A(m1P_YKOg#+wu7DBV!s&XivcjQ%y|z@_kz^uGK2W4=gxy%GVK3!nvLLNiwq'
    'BxQ9}1VS}TUAE)p+=G}U>Ru93rLkd+`>Ij&i}F~#;a^Pj9%z+N+<`es)%SEjH8)kIljRr_fxg}(Nbw_PMaCX#C4)qKE3`!%&owYT'
    'w-+z9UMf(fshQo0B6~iry`HLCWkRkaoT7X4^37^9yx6lVQ#5j^mwRS6S0@ZA^r*Xe(#}jL;WF$k76)sTXlj7JC5!v}XbnPW^($bM'
    'RaK0Uj^vcqtoW6(cLdL-K2}y`h$2Sk$W_EaR-CAZu0zpJZc)0?Je|gS*|Xn}5!#AZ!Sq^~a$dLNY$Kxwpm`-h3Vknid0Db|D8GeX'
    '$qP>^qMWW0yLxL@M5n}f03^qWEB&e*V^%$SbzlSIp02@6k_4*Jxv&gGmg&q?4(J}N455_HgWI|I(pvhHYM=>7vtm!|B_+gVPk}{;'
    'y0K|L%3-rXMEI^mHDaxtJX!iGp0#hZ&i>7W;O>bi&fU}H$=H!baxY)l?CQh|l8-)}=!}SL#HdR<d}QuNh%E`8$CH;k?{r$kgVZB?'
    '$tnbWv-2x{*Zg9=DzfMS6B{&l9ep!B)>xs(&@V9A?oQ<D1ct}9&FVDW!^frf6N>Ld@d%%aG2TnOh-XoH7vTYb)f6!i$so@vBtrwR'
    'N{HZzpPq*+2m7iCP9$#}{cz|IxJ8i(M>tMJ)iqRdj4fyj`p1)&5dUPcHu_42Yi?;gMeiT~Ma=W8wc6@cs;HE!FhrUAt_Vdooki(w'
    'zi$1)-$%K-R4hiWN!+oVJ&LUkXF*z(3%i>aNCK!{gPz%x=+qrF*iYu{M6R^Ipsz>r&KT+7!W{?QinjH9mI6KMu``BxGW3-;FE~t&'
    '2O&$!@%D+-U5hZiJFGjs6~+`K(;*Ak1@p(f6TF$cy{l{{*3=&;6Gm)7rTLT%O7AXNHlMmjub?A&EmX(tEK&zd3rnW~*Ax_`s~lhm'
    'SFn8sA5!%K#MM(On_}YZpqkXbBgR_au@<N?X)1r!lW$fI4mT^(TKfTwYLbzx4qob38nZ%9+5HE^kAWEkTvvz18n9Y|*T^N9omI(K'
    'hfuwIg)~qv3H(#5u*M>2&28Oh1T+Z9cQ{HEY6wYySD9_<G%#`E$4M_35b^Syh4m!_Yw~O`$Hycm#^9iuy?`n7Z0f??+sCi-ZOmP4'
    'ewBQ1oLaT~I^^`J@x%qEMfkTgr7Xg~x~Pn!LdK6)2ClHH{MK>=MSp<;v|v?$oc_9Bf@wrabCVNRuR$1{e<&#vys0#l9AQip?MgUy'
    'logNb8DzsRE#_2~Rb*AyZy76oGh_@2K$@LofGUj&4!VDjN)hm!yXysE)yxv`;;VN47=&BgW5hsK^1{+e&m~d!D$1CAl$6)~OgU`~'
    '+!A+#!ii1{S9OC(>r({vA?wy~c2(|{nE?cjVFK(PBPNnF|F<b`nu%5_!&tl}f*J}GYncSK;B{s+y)_TVF>iiH5fL3UoL-upCWhO*'
    '#_~t(J&00dg7sDFi7`%uVuA)Kb`G>laTh3KHLFg5YH6joDwKL|w~)s4d{DdVa*Hr>r4&Ks&?grNzpAwLF75KT2k2j3W$Y0=nnE69'
    'f9s3irxg~T$YeUGUcehhc6P@?>N|H{z0z|<JaOa6hvyCQ-V;#XR7;*weFR-mx3h{|r%Oi>Y6r*_u_W{46=lt5di@{h@#s%G_+wXI'
    'S6cbvO`Xb6I-hLyybM+e7t3Swlt<R5E&H#w7gfnCX=`ci%)53Lp5`<Xg7`C91ExLkOS5tL5V^mO=-ccLbQ7V{@N)1ZJ0HaFF<Q@2'
    'RU(8GXyVk!DiTau(4v?SrXJu)WzVULS5c_a#>L<k%T0n}zcnrvx^ghv_CNUXq>`M8mUEm4@XDG5du4%gRT8fU#c$Y3SN_x+(Tm79'
    'Z_$}Ye4Aj#phP&U*s~1PTUT&yoq9wA$frc5!*Li%+GTWe3O)%TFZ~URb};_2ov7*wsSTc*i@@|DQ(>{!!^2MQ*@uX>IvH&}bAIG>'
    'rBUjU>eXpQ3`q=dF}t&ixlIkTj$+*1J6Q=JB*F}<`IhboTw=_7bcoD+ckog}IRPmMec|7NHb1!L?SL5&q=!F%7{U(**X(33{d!q7'
    'Fp0OINeCJgf)KnVtn6>Tv_{<8T#!!Q#+KbuoN{UZMc5~lIPH726m^P`gAzD9>l&1zF83FUBSit55z2&#Kean=r>2zauH<~6j;m*>'
    'VPk#wsfU&ou}`}OKwB<q7iEh*hWi%Jjro$<-TztJlJtJIK}Fn&BT8&iFGu2HO8JlUrnVqJ4y?*75#gMsT66R_ba@`!=>UuyX6L1{'
    'GRs=BTv>KWRY1ghh6XPEPJk_w-IGetliMP#M0j-S9?!uV&$q1^gjJLkSy?wr^n(mnu(l+fg4oqaSIBb86atE<J3S&@O(pE%P}40A'
    'jw`tDdpsFjx)a8vpy0DuUg5VOE(<aPzDMY?)2q~}+B$BaiMiqNXO**q_}R1ZDSgLYUma3EOH{Fw>1=8by<c+hi;~yq1{)$6;s!-u'
    'Gqhc~c+uu?aNw2_F0#{3)~}6Qq~#}N^?5Kz_!qdJa~Uv{%qpzPNXgClnCO!$YDV!&Xs}+2+7u2BvsQK(B|wu`P!DB6ZzX`M)CH{^'
    'KiwZ2J(6_EgXMOxE^TrCV$2!pVk7$6489!u!S8la`<qR5Rg=x!g2xFJsrMF~&q|N8T|ty_7SqHh<IOG~!x<fdm&4!oDhyo0RT$W}'
    'Qo4tUa-`Aj$VR63|N2ctjP9*I3@GvwWEXzSIz_Hm@+n``nI6`IubH*$IH8k2nk42<;!Mjyt5Zou1T!{~utYl`b!13O_N2Ba5<Ena'
    'E;1#b<$aiFAhkA@V?)Cza9B}Z>GbQ6c)H`1r|M%85Rq3ilvKFw{Y|8%`sEsa9aDQ*?2Qq7dh<xy;nW=!4{cl}h_Ix{pB(3p(?yk8'
    'UI+LqvcRrwv5@!)_=+SjFIn;$5f}7AB5M(OCevwH(J5JgLKcfu3|}JrFb-Avuu^ZMn-%WD3WY<UeF~$hA4)PF!R$*DAStB9b|VJ|'
    'gzz#f$Ok1NG*um9KuF=qB=))Cz3H_M<ohaWS=TOWe=QnKbkiKW+al-4V&kYRJ|iQ>4QE_Ll~GVtC>tG;kg$?)T=lcjNnwW@_CK!7'
    'Ny>}Z%W<JnV3>ZUBG%PQy(G^K_i{6Ik>!<v5Y;i=;mT!;D&-ua7juO&&*WNae3`$FC{}*<{|^TKa99D2A<}d2U>eb26$O9u9?A!c'
    '`di#IUviL4>4Z4$Wbr!r=D52v$0V+f*y-YO%tb-Y30Rp9$WfV?1zKg5K>n@MO`1lzGRPMHYfi<>uGWtR%F5<XE>F@b^o95wp{OT3'
    'n>7#U4q<SsRFB_6uaZ$(1=OM4GgiP1J;quA9uuJ$&H^L}ssG!nxs=hb?3$2e%w+jP>49<lOs2-zY`PC+XLp(PP`ki{Lr6xW$73fn'
    '61NOPt=+vWB<{c$)+|2xnpIRONL|J?v!FsC9RidO-Ub-SJMBqIWTM@JIuWpOx1vz$XUpg)<EgOsi*(CBNiA~bk5_zCr>c;#1_V4L'
    'f!5RFU)g@+EYG7-R(ttqKu341k+L+(g)Bi@Iz548j5^qB>@oH~^7i_PjSd%Lsf4Q}k?rpX;ae^BPLVEYoUs%$Z|jA}K5Bcz7j+c&'
    'F1gIJHVr~e8<m;wSwsJd>W4j4*spGBf3vQ0XQ0XFEE|Gg)`yprdEbRxB@f?&b0(b&Gx>K-5sgA!4<aX-tOe4mw7|yV&zv4gRdf$Q'
    'TS2aOl>_J6n^%?~>rlYb>?<u5s`DVG!vh7XeU{s*Z=94{NIfIm7J6ru84<W7dC{%|<}Tsi4ou)8?V|VmruOS7FQnfC&mUL>VxEMF'
    'o`^o=4kQOR)cLBy!$|L?bXJB;^Bx6w5q`2QED=zR<CJgps((S}Ll)3$%>|zrb*0MyG7Ix){Avk)IS}dv_@vudVHoa~)MS4>#M4pf'
    'jh0Czt)^a?V*0N3!eTFG-e`73r>gNzb0JA`C~#Wg{IkERjP2p1hFMM=Yg9`LREYMu(t(+G%}hO<r?do`HcZe1_cj#>Fnu0;V_&(F'
    'nb^9V=umJb6NxYe=x%cLAHyUqA6)#%8p%Pm_n2(Gmo&F~+;&^SbLo)7MN&~HX*HhJmYp%QI7KL&u3Z{2;jCgUi;h4g=Sfj|C_xs;'
    'BwzJJ%83z5s^N&${>+e~3RuzekE$FqP*4^JKv%MLKVjEORqPHG=&F3dDZ>PG-gmJ`BcqkLkyZU0cZM$iMMy3Gd)h4;;z9U4Xb3Sf'
    'Nnn<gO^&jDFI<D5EtC^O)>j~3Qgn8=$cnGGdeCHOGw|8?F4mDjy4n=Lj|IIO8$8vnEZ^q7inw#Pg0yDs9RKHmVX_d}A7SGnz_=D3'
    '!g}<;eU?6v<l0G!62fW3H6y>K|CI=lm0^~~fq4V1D3sU~oNf5&kVt{S28@tZfut{?{W>}*yJwUt82SE~lbV@}O4=cRfn{?KF<7<A'
    'R;0A2tfVowqQ>1>f{)yh5<ichP90*{z@OhVnxBGHN{Lsf865|KIfXgj(&G~*d@-TqE9<Ik9C%A9GmR0Gn{*ai_(|ojFP=3is0a6b'
    'JTq_vO*tUjDYbqR^F8jJACE=o>Ef|K4*sFPF-!U^D1&EE_p%nN=Ifw~Qg$@#SpeJOO35I#(s$85kpzO}?+zw&tfA?Zncxw8I?QLn'
    'Le0)67Co_lwIpDRZ^&Nuv~tDbv760Tr&Xm7*0@AV@JeZF;c4pWaw0%lF;>yuHV*ga?FfHo^rpsx1@0<u;7FQykPgpuSt|4-EXh_#'
    'VdhA)?8$syofr3B6TD3C%qACh3JW_&X)-U1t~)$()n$fHPll=MV=QLP0`^ZeYfNO~zQ!N=0^doaNyU1@yJupnSE-FfT;3_HMii27'
    'u!|7n@#J?@{8~g@+M(gK9ZfZx7`^%yKy1kJC>~!ZC{6K-?%|4@+P||nXTNCAu_ehBB65nwDm#7Dd(q7*T9w?!SHadK)fv>_Oq=|7'
    'l)swuVsK-2sBj3XBjEVghuN3)UyCT~$_fDTIQ@mspi$L6Dkj*J^q2(RQwO{AaxzG<OQZuzVvAu`jmQ!D0Xf7BJTpbomL>bc0p5gW'
    'vE^~b5fZs9PwrgzkGP#pGH8~XhS8CV*cymOD$;a1l^|@Bg%Ut@aidBP@1=WkZS!P@*f}efkqQw}9kp3@mRCEcOC0AEuS^Ss7S0rx'
    '>1@T^wpn2&vI38Sf@$r|i0M=+vmP}EE`e~`LA34AC^~ajYHUGFrHZJ6P7~QGEidX0L!{6G@0O^-(nU3!2sln_kZHVUO+d3tPIlRn'
    'XTNCal%2J(>RcsiSrm}lG|R6Gv17;Hh+X(7q#g1R`N8*sbk56@#3B?eFipjqrULBH<38OH-Kb^-kpa_$<UC~;3#b=#B+ee>jBQnv'
    '+oKmVU#YaE>^!{KVbcsJqjVkdfK{4K9qJVwxk{L1(2<=rW$K7$-5=mnPtFh1S>};~nnu4#9WXPMhWMD5uO5>SYhsDG6L*HZid9jJ'
    '0aYhT$!n(}_@B0PUF4-mGw5PyJAncsad3px7*7ihyy@}ZOt>DvI^}8U@SA%siE^h`$Y4h2V72**eU83G%qKb`^D1AEAD;TPYrS%C'
    'Rq)epX|bR5hL}O*4pbV4a>@3mMMNQ%14uT#hTXTgvPyJ*5ji^qDs+s|sDXUF2n*d5s<q4QJR~nII*+{pe0a<uPwv>DnK_kSjuuY)'
    'EGlN80^BfW%o~CiD}%489*btocYgchn@J)|5nv*T-QhYgDS-IR?d19vdP6%=5>7-H<#I0Wqh|@fM2AvXX+Ip;a(_HBR>*UnK8yGw'
    '%V`p$QWI)+N-BiPJy{xJO)1Djb_I2_6H);o`C$PQG4-f+Y}XJwdAd7$6tXojmei6vS7<5qjbe7?qyVmq{jPbe*4xY}0?)W=<3N5p'
    'te=glq#te$;@qb6a|EKnOse_=m1Ah(n`SA+M3;gpC&Hj0F<J5=cWGRjC2e9=fnKRa!^=Xu<H<2#Z~9{2&@PM$Rwa|Elk#4I3IY%y'
    'mIO9pft#WdBQTXko}9#$g%PfyGjF&!Y9r=_-bkc~oYW?%C{4$qMFKQM03W>wozN7?%faTuYZE+Gk_v8HmB8^u7+7FmB%e?sI2<>N'
    'yK(VQ@A)0EUt}LD9WJ;t(SJjRi;5>@FPCHsx_KR5&Og}2qOMBx6-*@-&ojTLx`~liM*!$mf{^;qP*9A@S(;u7Vt$;7fFe3X4eM6!'
    'Wpik;;f6=)rerJ_47gy3W#m{2f=VBkxKO^z;GR)ehG@{78}`7SN{=VCc%Ac1GbzcjIfw&^l%02tnMWl1<5t8PeWLFED(?qclhOk|'
    'URdbgUWVZ`vfrVZAKO~FHuCcLK7RTqk_ULNX}!!{4IgKvL*#Jui;rUdRo3o_uKZw!UtaWDmCoeoq<wggR~(g?cu&%&4tG1L#fwS='
    'w&aq}P04v4;SK1-opsXJ6U@9ORH=4==s6A#_73H|0nsa77oO=dbSw5-C&^xq!&#N8XA9ItrbV(!I%L=7cWveUE;#FXb`ntSX-P_^'
    'e7%(AC8MMD=@83%U?G@j40wSSaQt=XZDFA^!r%GSiRXOUFIe)@k0QaL8eD?KC6F?ey+aBOqC&LqikLxO_oqX{<J>^9%86ssKz1{{'
    'q0j?4P^E&QG$n;Ig)tNBvubA+4k=|n*Ljjd&=w^xY*)^tw-wQa?Bh6S3aNXeKOM}Ni^yw;q#8k1n=;_gNhEn?WE*aeDoO{&$yKI3'
    'WG^G4Jmlr2d?B|LQHkENNDUq@RKS%bPC*p~t1Mz5DhTNC_Ocd>T4cQ48N9<i`E{|FbOj^QB9<3<`%o;8JnNGZLJ#oROexghiu4A6'
    'Ki0;HAH9-e#kV~<uA_qSNDN?of~t69*h@f|B~wq!UGXf0*{S+7RHO<<u;weNDv_k;WiUv?F@*|6RfMD=I<F3ba%RBMdEzx|iDMXy'
    'Jtem;YxDAgjhEXLLlIOqQGBsE5_SZl0HkUvAEOEI5Sjj`lC-8>hzBJ&U_P*v0B)qG&X)9J`}|egRB>b?Jt&z(w#9iTH=OiI728wg'
    'O@|*L@>|qw+l;VtwO;NDkTdGk#~+j?%Bl@w)QF5|MB<97jHN2HHk13gQb?}>_-Pg_fI}3Ib*Et%yN_Ok###qh{%m3LR!1`Cl{JhI'
    'XLE*CkG`l@QdB^yIB{)nXDUe=r-xfa3gaS114`4(1qf6XdSV_LFmzLmSI;29wyIw7)Sw!Zs{%>DMeR3kjL{`Wr70cfVf*l&T)+pG'
    '^2M!Q$C-Z`$QQC#e{EMygmjlisWX+$cJGAa3R~M?_jtp)wEZ|*gRn>98&dBcfGL0#>aIBnQ);i?w@pV7r1r-SZi>=KUi%<8X)Xqw'
    'g_^96uwou|N21m+P|iJ<F7E2#K-M~3ot{L3$(Vs#(7F6NSoh`3)1#iuJ#i(GPkIwPWswV%`-0c+z?o4jo?dX6$(0$TMEH6`<EPZH'
    '3@o~DR5@z3gGNd`taL<sU~O`5=SQn2jpv7)Ad<pKh%ep<ay=85FqwATlrVB|jYFxG2J0y%*}WPqKZ*23OA{SEF#zjX%_96oxupd0'
    'JQg6V6cvwKHDrPI9;%$PYJ$i}NSA_!*eA)W8NrfVRH8r*4zkQLn4;GuBEl7&?AfEZJKWm(fhuI7vvid<%psJzW$(n$PN!XbL55zr'
    'CSGroFERc)g7_8<6j4uTV72_?QHz~Pb(yKmPXAd}k@c=Y&l&kLyT7uG-dFk!Cb#^i1d%f<Z3o{)RSt&DM`m^^VWoN9_qpo8yE{bT'
    'g5lAEr20P2-$*d{h?izPKCTjvC&!foZue3>;cP~4l@-81xxu(fY!tE)UOEC$faO?mw^o$`SLM#0@@|9Eltq>hW|Z%nDa%_~&`jRK'
    'or{rr0c+KA3ryVj!JQzyPSI1Sa=T!asUFY=1&RQLDsrKTQEY5BVahpP9385|E6N*UFNQKOa1mM8Li;p<ZU4)c2~vYhAVm?J;?2J-'
    '-p11>o%)ZO>xFL5>5oiIW|U89V^EX})9T4!ERu1Rc_0RHkaw~SL3wj^-Af7$3-j*G&?iSGNE8l=Ozht&*CU$!_g;@U+Evk{9{4~r'
    ')qA|Fg{__QiI+!M`u(c=0C)RE`FIvMW6*~+dd@V&da@$KGLEo9PHCs%>TmzWt0E0(@EEM2A17YHtS!sIxl{L;Kp$nNR`|=Wq|h(5'
    '+ORf2&stvQa_L@Anw7ac^G&X}oZ?>73gCo%vsnW*Fh0+IJCyblmq=hN47+1moYcv8%{!CAD=Vn<??N9lEEfg&(Fr1T4Kif@I3T|m'
    'XnzH>8TNOgBjKu72fq(@j1m^zWctR{0B6unq*ZAu316JZh6a$NmIA%id5YpHj)uzAfcpNCcbR3&_lG1pF|n$P09Cnlg_TuSeGeiT'
    '`24QCOU5*_mmEmp)%mvSxn#L{2}h<!gYLMl%wA@Y9%*$Y|A9>;LXBI7S3ze%klLOKX;Is`KW(M<VFaCvKaz@$3U@^hlY57ZJ|v{-'
    '@~mQz!I0HLvL1K{;WJmYagbFIZzZd*Gs(Iu6LvcMiY)vp;*@-dof_&{-#i=~j|{F&QH;g8$V#<krj?1B6f&b*sw)1EPE$owvdOUO'
    'FDQ}zooqU1P&>7o9STlG?3t6P^rbG+3zhd$4N|9MODYq>mS|J~ABHomM6pXBlzb&0g0G|*uM{*cDrgqfTUO0;Zy&wXqp><ktMx&i'
    'IwXMv4Aph&xOgSDx+}a;FEB<666+$%eof?(qHgH2trCL(eMLw^x%^o(exbxt+YRs-QrZ*A08l?O6T1)!4^)AP4!mtN%T#zmZgBX_'
    'fO1!CkO4U)eoPR`OaL}_GVYYZ>1Td9VSiw*qc$d7xvihYz~WhHo<Z=oUm#Elz0}i1O>}tnWR8t2j2f*+e?`b5LU19FoJP(W(Ha39'
    '&Z^4i)Wlw;8^scHQ=Jj^3L9nqK`aG(^dK?}J1r#d#E6G3VCuoVv2!%!>IDcKZLcsVN~ta7kdgO23z7V|<Bv)fXWSyyE0j^{Z*~2+'
    'I~Ib6+emZY1;Qr|++?eu%qlHK$D<e|1lffO1T|Kam*r+lQehe<#SJb&-&(gm{+3Beepq!gs@ykKeaby$BW1b56aBgi6H^znYjRc+'
    'I-nG$9PHRkyg3O(zOhpEL4h)#LKlpVqcB=YtGq%}rL=fEEHcy4+Aj-35aC3W>`JDf`WwVS;vU&b=YKkCWyGy$;Hwq~ogyTjCZ$=G'
    'dE3Gh8Brzsv3?N>2ja4`|KVbxQa%}O@aqM}1`NB)=Q2N{L0pv3LyAWmM?yq*`711Cc=eb(PO9j0<oOGs8)Z)&pXmbGeLeawDsloH'
    '6ZhMpg7zE@o>7TV&vb5rUX;`Ufae^m#&j-c%$$>*=4|jx$XAb?$rLBdq;k*`94_7}5Aw(kBxSZr-g_qsIR2FH6@~;m`Eb_}Nr<yZ'
    'i0O#_x_`5%cV{3nxr-Y^@rg`c>FnvBd~_ZR{5<7!aq5T#v{Pryj{~fFfowWEE3VP~XiQCDW(FCx8Mc4|xzrTezHDP^C#zz-`JzKU'
    '%p<Qfxf|O>aJR08n017kRWFNe7N31mjXOkF7|gQoBSvnjE%8u-z}$2YYjd99ftJ;Qb1D$bOmdIr!E<bt1ZhO!2FV@f3>X@uORDas'
    'ZH)Dz%}y=H3#t8AQLN{iv;Qu06~MC8<iw)FOTa0t|0$OcY-t;6gm*?~gJ!3fKMFGK`0iQek&;DvZBoHVr9;vCrjjY*r1I8**l?(~'
    '&L*?EZXphggxJht?i>4bpYcSy#W+uekenxdkxMbJH+z|T4x!VXlq(G-=?bY>S<QrbyMj@kIcN<)skU?bmr_rVz-*^~-YleX+OJ8e'
    'Zp~TER?=K_9{J|&pkJ9~=G{$&BB);F-fP|09rv8lJZfp=IQl`MUgM#~z-`};9K|YRYWX8*S)!7nC~_6+15zGUdxqyRWlCBhUO|7F'
    '!I9R;XS@@spt#w*YQ}{_QG)U`cB*X%fUXo8q*Rf^D$8zTT_V=$Y08O#;B*Hl!p%*<e934wd9R@J#_>KZnYo-R6xAIL4H2yD@gfO7'
    'igL3;*IDn*7W-bKN0jUJq@jv`6n;xrJrc)@><aA+=}0ooB+%S6&6hs=E1!E78Obr;pyfli-CUMG7Wo=C5BO89mH!aN%a3lg_rHxy'
    '3i@|whIrO;^(qSrtT<jdk^FzzA?TiMo$Hfq-Mn-Mxm56)&dg9UUEsx0SL6e{4=6U$AN1G6F{nJ6(-2SRVJ-6qXe~qqu3XmH8Rwt<'
    'B)}#kPG6KwNn9}AgBza3yRVVoU)tkv`FZrC6J$Vl=FZ(#jnpK*@!>r_5&E#EGdFs#R!4dYwU&i=OXDIRRM6S&ZMvr@QaDE0l1f{}'
    '7^=fb(P8+2Az0NeVw>_A^_h%BBRpOl&m#;#BpVuLMRF}(9E)iwy^IHR5z;V~D~{8p2lKR6FL=fP%&P-8i1T644*>_bXDKl)4pH$7'
    ';|ISO)Q0vjn|g|HTk3WZ5-54Kmg?35RIVN02k&t{t;iqc@Nb>aa}d4wtRRWyIZZ*58$lIJn80Gw#>Da!PVrNO{6l*<!myL0Dl&m^'
    'nC@H?P^R4SkQRVvxKzsKMBt$K@IrS{NZN9+OXl(<Caw-bEMuuI97eiI^GegjZ9!^mB1s>f{Ly_m#Bn1yNKK&vhD57Wr@Rp%VN%(K'
    'N*V-iXHME*m1#bOU>$p@%pKbHI5ne4`Bq4i`5MlPEjQ;BwN3THb;P*mbP@JJ-uHeujx<@@vgTRnIMKSD?hK>bSSh&-w~0=Ko>NtT'
    '=^q~j@M+{dL9L%!div9QWWu4HmYdj$>$2vFL!wQSNxq==>xHMXKuO-AtC38agw3ek<8o#x_xDMVZ1c&S+jy4Aq7g(+DsCf0K}27}'
    'CMdNN7%M<Iva7gxF#)O;G7t6wy=KGKGi;R4ND{!7XRW?!JNLP{!cW)tbV}YchcU^JW*V_#7*!ok9ZX+1`}JC!JC`N5WmS&22e;Ev'
    '%8hk8Z{GFN!{fMmL27FHBg~d+y2!jxS?$tyjweS~@H{xiUmRU82u*G$geGs*@*Z$&IZ4b-UhI#B9BA>ZSY#^OaSz0cc9tHZ&a29#'
    'v9BJhCpsmN#?@mKUVd~=MI~IaFr=7fteNq^CLeCrJsa>h<LAj)dsX0;zrXM4J6CWL7{-IZ1RG>8=TkVjd7t>?@l;7zaHbK}I^tc?'
    'X4hf+as#BZc0u259)y7J94Y{Wk0QzkTRm?G)^<Bws4wc5?D4mFW;e5jD&eGZje(5~hw`s<g^#{{F(m{q|4#DMt8_&c$dVO4wH3e#'
    '1pdpg&@|2AS7`;on8AR7F#ji}`fn$$Nfb=KPN$qDlH-i;LFx@**I@3hmM(k1Pk0tXbZSH?s-bQX$B{Al(o%lhreIu;Djh<yZEsaT'
    'tBMFoAkfAL%+nEt!<YwWLhgG8q1a*Py5(?C<OO!_sz1%|C&rl>AvRj!<jrJhAyZ4cwKupaCQYd293717t(t+*1DG!1&xfvvE|ShW'
    '0G(CjCob13>E|#~7x6v(rQC~Fom)XMyW&lcI*=(4E@ICqOPron`Sr=Bj*{Pm_mLR_22zsz8tSl&4$Qx#L4q9HxJ;bF^ys{*J(5(H'
    'o<C;><}O`4ADOx=@{v^a{Ny}iw3YP^79nk908V4Ho@@{(Q>1V6mAVeu!n*1W;cUiL3-;h~G)22!Msn*HHx6`e*b76ns|;W|`t>^;'
    '4m+LJlDSFAt7Fo&i?C;vkDi?IvmbDq(9VkC2q|Rc?qPRRm300l&D%vEJ4L|)CJuNZ;c#=R$gh-E`a|~2@j6-1wd?_*!wCxkpYpt`'
    'hUTkOTaHHwjvO|L|E7PKs*mt1)Er%-Mo0PSpfreL$@jvW1U7!sX;&jr95oY^UT-f{DF@3+Qb9o4#Bk6%vtJ0q<(I=7L|#&ChX<`M'
    '3f5n#*7h(Pbv~^VE}pTpK*0&8Q_2yczqDx7Q4tKLI2`8t&Vpyeu9d4`$|z@z!_*idD0?)qUJ>!M5CBT<5(I0N_0U)ma+=IrT?}pF'
    'jAmY(N;hGUZ8?CCwS{_-vZhmgy37D#8T*BXtSw$lv!jL6H`&U$Oe?gMeHxP*ot&d58HQ>LspvyhqKe!xDg;3yfS|<GoSf;G_(fm?'
    '?Jv{IC^BHO70$vn9=<)MT-OthUG{V3bB}lR?VS9fb=8(5QYW**A%+-&5IB-a0FK&(d%1$QgG16P{vGB0`c+6N9SnCLyYKxRDs)}%'
    'E?^?q=aO#tU672g+?>2Rlj)<AWYk2T*mJ1NgJv*KZB56Cj(io2uHi<!x1%_tsT?7lA){)u`BZ^RE9p`U&xAMRyM@Q``v1iLuu1>%'
    'Ot+Pk4Akl3*W3RiQP|qo{(FJWQ6Z3|LgDk{RL6-17TBE+JKysOhTA?!&(RB9+3otd<1;G~{Ji|n?<W|_Bg4){zcqd}uMfZz*5mel'
    '$KifLCX)Q`>AFjc4@~d>e_gX4&q014^xpyQ|LY)cf7$*N_rKNcV_`d5pZn=F4kCNb_SJv5^Qr68Fa2CJ0WA>za_W9O+_|0)3ui~E'
    'htI3S?tcF{750BG{gnU^+V{PD{+@H;cuI9YU4$5sbMVYGvtjn<v}!u6r~c|t`KbE$JgvmPJqPi3fT#5w(4_nwY=4PyJF45K_%}QJ'
    'um9x#RsZw(Pr>Vd!8kHGWj1Q7-Tn$rXS4SDfV<H4KQp;ZO|>14Uj_CvQ+TG?6bbJph5ekp%uZQhg4&M2$%VbDp%!SW$#!HMGG0*4'
    'LbMS(1n*)R*^G`h?U0a_ZeLd^IU=e5W6l#0KIA4-?4o8nzZ-5DlxEMUg^Xhpf;G$%z_P|^5mRU*RnUllPZGQ19QGbwCF2tI=Gi;H'
    '9pM4HgfaDL=C$UDh$Ie?hHiFjY5_k*rld#%TNjo{#S(&TFFaQu5kU%Kwj;j|c2B6S7E|qT2o{4eMzLE3yB>5l)69-wHXe@w>1&{+'
    'oBTPNZY}m&_=JGF&h|)RpNZc-Kcm@BVCRP?1Tb(hi_)|wyqnr+9n~IZ!MTAL+b-KS=hFChR+DXMn8u5f1I4-BLNgHX+lc?zRS!FL'
    'y&G;^)0IaEiQmTZpk~<2!9%31^<qB<u#z34WT<^K*mLA`3A7sQ#@TL-V>ks(@i5J+L0X{ZWtg_5WQ6k>;lTWv6?7^%X8K|`lO4YX'
    'zjE!(=B-^Gj-hMWKGV8sMmPrRMn>dwWIQGmGqNADr`~YiV7%FkD8(iX-VRj;=Ure`<2ZtC(UkTv1HQh}jLy|&S;N;=S31VzUkht%'
    '+ZzUF6df9-%Gv}Qd^a}kkdrBV`ZRV(ySQe@{54iM!|Iv*I6}YCmQm!5rTS<~jwg#_V%l=)HV^Qe;Cmj!7G||C`A7L?KWnDBT>%aY'
    '5G(^McU;v>9;nln>74w!2Eg77rYrK-kWyx!w<*o}tD-Ju(zHJDSQ^Xe+JXqYah*Q2kWF=~8DHNcdBR5<9Zwa|=~U*hn;j?z5VNYo'
    'W^>`nM=mOUyn>w($0k)nw}o$4#P<WvWvWLpO^xpd^M@^+E}4TA)($shh&(&eb`%pbQ`2IA$II4Iwr|7D7>o~4x8)=Qv?C_Fd3jJl'
    '8Pa}iIoq3XOaL=xtUX*Dn~;Md7j)EY!?raLLgAE#=2J0eY<=QM3??F{VG7W|$(wm=PZ7_3;Kvz{$Y7%y_-$2y==K<9#;pLAJ-*De'
    'HqH{H(`5UtFeeujh=gsi+oYVl7l1R^>DZkLT)&g(;FhDw7rx&t2Akrx0Ql~K=M;j8CC(ZZ8pO>Tl)x;lLiR_>CHi%G&$eJArxjd3'
    'HW5bkInMaS7@=SRONhhGU}8|qTdBOZ+t`Cj`T(7HvDpnxdPisCS9ICO#BW=&)1HWq;W?Z505GlC+_;VXC-(o9g0?d|@AW_KP#wG1'
    ')FMQz*tP*XKb<gZtQ3>W+}&7**aWi~C7daA`PV*82DHYFfK())*Pc9E>@sGV+qNKa$b@YB0(*bf8-O4-!D^F9zXw^~L$^0**Fsv8'
    'P4$uZI6=T+@&zl0Qh;E-)NI0p#wP$>+q5G)@51i~ZW?8@LJ!&$vF>ddx5@J-W3<Vf9POd~lWVZqm)M5DpCbppZM$Xq*TczR7i0Ty'
    '(Ey`WWkN*rc-rTitsT1_egp8F0XF80ItGHJo5a-a1IJ)NPK#*>JYj4%Hk+!6aa|$n6rg;mo&ZooJ=@lswW(wN#$jSdhfpDScWh7M'
    '02p{}c2@+4I53elZ$i^ffhT~1A;T1jiiiGBG^MzqHp?{y!0cK>vduIWy&+T1n-(;5PDm!Ubr4N_@s!D&TTOON?bif`nc8BLgeL{F'
    '+`hfqb?F#v#i`k+DPQ1lv!`zY3rZGs6Ig1tW@GbXl+>JdEnPRQ5*csOC=4CLKi6zmiWL5=BWVH)5|UR?!H;KiCP-i*-fw!+u-%DA'
    'Q2oPX;6`7EtOdKu+<jG`#*FQ$aY`j1`IqgX0j?b!!l^&(xqu*$11y7M6RAfXQ>W;5%Y$oMz=swy+wIi#jtVu?CVHe;bDm+-B9VH<'
    'lVTC!f!$my12EITQ|v(}h3H{7EeeVjRXEbjH0<G;TG)ml+w3`Lu`wEN>Sofu1lo#j_n^(Jv+7*VwrxzG3M^Y~2Cj)Ay#dBKw6v&='
    'k$wO?iD5T`_lA55wr`qU%+u~<h^o+usaGNvWzw@2yHXAS<7Vp=p&6bdgQT1)Cigf%_m6ED$Qk4Sba^}HqKjf}%xEfjNIC_iYMA&i'
    'ZGjsQ*h%aOnSiqUqBjiNKTRkkq~YQiIVR0!M<|-llT^@9rG}2-S~3j|40-$nyz+J)ZLB*vNo6-dJfRyy@PXZfVEVZRph*rBw%mu9'
    '{Db$~a@I-)KnKeZwS{?IK+@V?Vat}co_kZq^N-YXSvRxWjy^eq;EFauY%0X$Y!Fd?Gr6cY!wnj62YHVGUbOXKQwFP?1Ee^z$!1TJ'
    'Dm@){0T)n*J_2`3M_NNjdI$MgO%!5naR69uQ<^$ND$N3bMNL=5^q}S*l|Eqlf$1I`Ah^>uf20X<AgeaiNJVGL>R={p?M`uzCZHnN'
    'iJ0D8^rfU*w)3u3L=)L4O%gyy&?mq{Ih*Z+{*`3So)hXEt(Cw@jD0i7e4#55>JFbBsK!j`z=i9q2`;cLY}jJt?S(~SV!y+%&?gXq'
    'EdlB<CkSbFdQQ-#^%Zcj+Z@C`uQ#C3fIa$I^^I^R_hI*21{AHqW`bS1J6+@zZonza0zd+@VF#B1k41-RI|OAQS@LWh22%tmm7Q1u'
    'vmkTxBO?x0w@ER512HXj&RAR=fC#e3J5$kpVMYwp%91H@;P%9AwC$AY58&vtn}Sv)D1|MzCvCzK=mw}SuDJZC|F7|v`ohvgGh>tI'
    'Ooqrxuy3L(7%)8{Cwtavk69XqJ-+m495xwj#YqGug%jrJv~r*_RD3<0-@fIWN@%9Z@V^5RV)v-Rbn-3TCYDWr#)Zfo+=P?Ow<4)Y'
    'wqKYsrWmX}xEG*{ms)7|!S-JS-iOYT>}Jy}qoryB<7($nU_b@mwM?rqkx}%k*mD4M?L~VaO&YV7%xX^0mQrC1W^8?H3o+@~pz3Ge'
    'AWTazqXhPYZwPjd0P4!p=Z*k{Y1m{NYe%rh2!LpHd2io~o0qg#gB;H`SKDN|_P!~^PB9x)yX!=p1v;gP(cz*7#*k@2ak`{|9ouV`'
    'X9SYQrmf9hnGldG)Bb3;J7*Uw_RMX=wmF+!XtdIBINA~#P*ZIK%PxtA1a=QqvmFc@rX@il`-(P^ZO_&|GJL_o(_-gM)t>}1Hm&Up'
    'q(_mWvp@?mfgOEyAoK%mp4LWU@Xf^Vq^U#pPb}vWwKgh%dnQwg%r=&UHnrQH|CCsQJ#VYS^d6Ud$P$>?1Cj(C6f3*y#l#Bl6N3{b'
    'T1S**RDm-4<E%ObC{_)r-F#FmS!h!|Raht-z%FL0DWtwWz}jDS3&zwj#hS^zq?-WUs@o4Xplmn*2&g^BFmlpwfZjCNYSu1BGCSS_'
    'oie~`Ci8Np*NQ150mVgX)iK#j6CSL)iddA)Zg7yfiNrC}cNqoa;!A=Y+D$Tzl~1yfIL(wsZH+9~(Fh~fF*aKG>5?|W&Zs`-bkOHJ'
    'y<N7$+nm)vqHE6dYqJ740N6GbxSksq5quA=>N&AqhV98+0)qtua)VB;_rq_K05#I&g-!(rRv7Z-0s2(2#85Mu4l(GbwvTk}<wF$<'
    'TenSt6OXwycHc}Rr&xxCZ-0als?CBbl}#M!)5xo}yACs4o7JELA_O=A^o7jEvQOB}&^Hd);R8hx^#%m_8{BY%R|pKJ?GYV58{TC~'
    '1=C#ZA@Ld~;Beg}X4K9BMju;FzBQpbkeM`Q1g4?^;IbLEnY!gL^z8)TW#m18I%SU>zBOJF^N^Z-J%Umkpwic2C-EXPQq9{iF$D?A'
    '0fv!jCdd~Epa*=a0lNP`0kdqXAi>#PkL6>J9YH7knNT8|8IzV*X1b%DwQcTHsfZl4g<wxfhe!rDwZfiF(*Vvfz!AhVBtM$1S+H#V'
    '6V4hEE5a%K&r1y3;`smgI<p){mSoB9CBFl>HV=#G{cof7h^Toa(3Sn_0aav1Fi5AlnW(A^WzX$@mu6zb*VwhR6>}12M1AFQ7cZ;p'
    'ZuM_)6=NHqQRU{T*tt=!#)t7wux~QV8U`XzC@a0#;sypHiAp<Z#wXFcBD)X>5#ZL3m19BYSa-0ET|lC-f%^x*rtu>b#s9~Nat*YW'
    'MKIo*6(qz#=08dJ5$5l@Xq?}HykgVb{#SGnaZUy1(BqD|V%)v)HS1fE$|kUDoHFhQL*u%ETC2Y#j2UB@t@m*Fz>AflqgzJdXwLTb'
    'zhf*GOEun)E^*%$(Z+Y?9~bd8kmvN4CQ|dJ%d2CX32p2vo$jGt5A$;fob=NYG6^dEi4XN(RFD6==M(i=l!jZo_*A@1Y@OX*4mf17'
    '7fw#9l^BYOuClUMc5z}?U$Mn{83;u6IE&~Dwggde|1s!v$qypl-25f`FpAk`SDiCK6aw!kn0tMFk;MTW3%X@rB#M$iKyk;HhpLz|'
    '1X|6`20)I+((t+fW-aa0Bb!e{&fW1#IG8<{6(70~-B1%|#by>K!?~~V5K9Y7gymvW`IfPfs)O|v=J5(qW@k4<VL9AX5B~`QEiR^y'
    '*{a~QIMw1Q!#&w}pS4vDCIqS!le-!undToi3}cT6d1AAj@y}<>hj9QOE7o;;l@bG<z@p`094ZJ}Ei3Dw*zjXP&WCt(Q_SIlfuT-p'
    ';Bhp1#{`{Fr{#3OcqBe{9CAL&CHaV5m>TpxxX@Tgfe+s4Pv2t)a`S5_b~!FD9klU|vRL|2g1b}h2*s$11B0sNsPvY?=@bX<%A+Iz'
    '4O_b}#O3~tn`N={<>63i?r>pRo&~YmM-*RqmH;_oHFH3<+{jm)3)D*^_i?_^Iepx)kB`HqF+KDvOq?n{B3kX%D$$DxfVgr?qACHL'
    '=Y|x&-fo_TY(eA@oLDk5x1gx~hT146_ncT0j32hHWLJSO=>qD@QKWP1S+TME9Ww~h6>u9B7WQN?blvfiJSP@;98}l43Ya@yKVYk0'
    'Uwy-PiCwjtkfPD?SYQ(UMZ!@!S5QzBrgDo7oVlGYkyzRNa6o%b7Ihilee)?mFkg=^u}>imgxFBdsmug!F=L7)a4<pE!?<E}6a5Y1'
    '+r)Mf-{SG-o!1$2OZWr#vUo|tn|&&Q8YxQS9r++bl@!%f0Gs>;ZkE^&>DB8Gf*YA{1QJv`4IinvSX8UsgT6(3C4M{yeNgHaGp6Bv'
    'e&NVEc$Yp0)sBlhF}^`P-dw*0*<=hq!SG<PT^WZGO;cm5DRG18l5X(_*`B;=<n9uueeB{MH4?@WFA)!YI14s%jKw~x4@GiY6gUTu'
    'jQ?X%M3imuHc$S$R5>UYeAVg3%}XCvZ%BOUfCgYoeGT;Dx?tkb-3oap7H<5|nf{&+<Ap#`+d#6*#x)Sk@&-W2OZ*cvMQuW`{i2$u'
    'tyFwGVv@?88Cz5J6Nrc@_G6#%2$h*BK2dIk$Tev%>NY=wnZ7iE(N!WhRIS^@CkT=?1C7O@4^7Spb3%8Z`c-aTqeSt&ObmUz7dCVM'
    'd|X7vS8)~e5yUx+TOkf{o#;}9@y)WkYYgj*c_x=bg&&py0lycx$&b5ywP~W~OT=Z2ih(hLKID+u>+S5f`70P25A+9`6N?EIOVy3G'
    '0gpD0+gyv7(jS(J@1`N2!&r!(whvKS;v0zXNH0wf4)_x|SX1K)iFX6kbpeKQxG8V0r_40qVkyP8nnP_RSuL)3_uu0fh|2bOGs20D'
    '>A+zor#UnYIEJs&^^YPV;+|(vrQHNd)dEFF#jjVC{byWpK$%`a9x#F2w~t)(nU%TvXvV(i(rAXa;-)_qp7C&TTI%Q@YQT+2A-DZE'
    '>9<ZMSvMzZAHw<*i}AnyzvpXH4%czMjG5qy?#SNR+yG0_!|ANh2c^Kaf$MXGMUl?Nki!mH{PE8x|6LiG@z(0=K1B@^XWMbXE1(o-'
    'ZlH@dGs0hE2kze8_zn-FD7@lLwf;svu{4=y?DB9CSmQ95oe%cJD|4T^fhpKSmQH*U9U)b!<oKwJg3oy41XejPEt^M;GdBL-`kF;*'
    '4xNOB4v&oL@wiN*w;x4o?8@DfAb=8co47dp!Js%|*vGSWhR(@Q_Lx+oelacU!K=J}F+-D^oo?}-4vr8fd%ID;sk1X4>|r571*i#o'
    'V$VA}mQqjDv*Y?O@%&mIas0*ISKSVv0}<f*&X!#kja_1i#Cj{WCoXD?P0INy{6R;g#Y%5k(Z^eeT`@l;>XrZxv9uC4VQ9nfp(iMk'
    'uN)V$mi|@DoeuFVB@1F`NXv6}>fyK%Vh<?IrwyAHB$t!;5|E^pMM)+MAZc)(jx2WNpd8qSVlYvWPQdv0nT1jOucKy8Vj2J?O^}+H'
    'W^&e@+}Jtex$blL4`MaxW1!DGo&vqbCiTt|j*gCxk#8-Ij?*Xywl)QJZjEe)?}MR0peWS?0`K*9LKrMjo}JwJVvC)NZcpxXQFAU%'
    '?ECE^G)Q}b(IIcLC{%ZIHwmA%*v?{k7B@B^UQ_AChw$bI{|Gw5F=`+9s`@?o@aPHw2McO%mDgyAofq?0J+WZXF0nK8n5H1eC2j(J'
    'C^-QJa0pQDU!arRsIdJZ2h8QDC5x8taJW_!J<H=YB%L@<#zpq#Jm|P5h#86~-{K$Z#fMDUA%+d_^%(D03cu?=hUOx^lkFzw5Cti!'
    '4p?k@d=-}+`;gDQDZkbtGK(J5%8I)&AdeYO(%OK+%$J&)w8q)sivfTCGPO#&lt@TIOs12NqQ?N8TFk#6sE(~;=heqtkSeq;Ka8z('
    'u;b0GHH{K@Y2Y!m36jGUg?sF<yKB22wB@7Xq))34v}73*H`VgEVJP=04(4KnB-@CiPPHzGvI7|M&Edy8c7{v;wD{~KU?MPR>~Ok^'
    'FmQ~mJ&<PgVK0~A0UgO#cq<(-zJcpKSH`ddDwA8Rh*o29#b=Ipq3?7n{4K6!yiffJ_53$H4xe#D-f$4PK#O_;`d}Bc#V>&$R(xV='
    '68`|1Lh-G|m!%)Ti6~IkhMQq(nlkC=rg>pON-A<9_pvyX@)>V7HYBwG(Xi;4h4iIQ4lgO-z?|-!kVSQ*+jEtN%_%IwKsx?%*+1w6'
    '6)?J<AP@`U)pE~276L(On|_}z9RV+~_G!@T7Zle?Ri8uLA;m-7-EnXF+fi-G?K8W<lcE<d#h(|TqpcXJ7;HgM3Jj>`fgZETmADes'
    'x2pn`8FzQ>NU^!INe<qC_@`2vtpjC9G&&ecs3+nh>C04H(q?xU$3GyoKJ>O(`~%YlJ<wW?o&es_C8*g>Vp1L3W~_Ms0#x#Lh2ixW'
    'QB&N+Y}>+7AA0(;>wo7T9jmAkX2AYp3>Ag-rGLJ^epCTh<Y+4})PX!V5_kZi;yA~)<c;(iMNP@pk?h%+$40&RAX7j^N{%vqAya&3'
    'aig__Oi_BNi`G7t480k=ckY8sfe|WDq2xd=j-xoxyO}>^z{TkoUtIgfZ%l9ED=Y3s2|>jhnPQl}aa(LPgTBprh$$+zC{UI!#gY9-'
    'pelDqst(1t5!s?1kDy`47gx}2AxyD5CrY;BC7n63=(_K$W@o549%ktuf&x2pcf7`uwu|b<5{}e^F3u=#JYJckWl1H+IUOlx)frN4'
    'U6}Uui5Td`y*h6~rV6NPC#P*&t#(L=wI&IeGOTcrnEXoTDDEq!%Vi}*q8k_|!}i;}3KTCWo!orlcI{X5ulB|Yl`^F#kyB%Z0I(-s'
    'vi-s&CTx%zzFrbD?&&c)xM>N}F4KpLt)*7+{YEbd#1PwpJ3Dgg3xpC|t~)DA|2F09+{8)TPO*C3-kvIcqTo8}kkMJF&|s_kd^8ql'
    'pD}na?!jv!J~qelNuY#})OJ5!n!}F0gJGKDF=@_B(_vKKF)M@O_SJXsL?8o`mYW)$#6#a?EngW~#+l*4Bp@f&*%9X}kNq9DQf+xi'
    'F;|T932fEsJ4d4mzHvai8e5=E&2T-6<lJ0w5YF6KWt<lKUiFs285L`|YYdzxQiV1d-}kBS#EJWvn$s_M2-M|ZZ9aJq1)+Fw#Wf|3'
    'N5)IBbr|evyN`V>zAL}$tAZ!iQ|&W1<H1LayRYZo+90aL5iwWpt<+0{=S;EYT``a^!<(sl@v(wqeP}mDvJ_}6mhACk>B#m{F*C`6'
    '<U{6GTy+G-*R=h!urIlb-JO|Lsorr_ji@Iy|5y(PK8{Wg3UlP@Wt(n0m2P~yY5WrtU|yUlw;pr2(5!KBCQ~l3@z!@FSBQX8aW57B'
    'GY<bzZ!{s{NmK`2J4PRRtVu~Mvt)pa5u@RmUrme{#`XH-+&0i*PBS*2wtBv?<ND>h?sodfo>@$gHq&*iFT{7(h@sIJ+`e8N6N$Le'
    'ZTjEI&S6gF8Dm@+3?LvY>-`C6Q?}RP--hhZP2lf(X#0u(a7yS2kQg-Z;WqK43}-cXDGbuymYSmaE`Zt$%>pST!5+JGriVW1F{Zh6'
    '#;PXg(=l|hqG)yL2|ASAbV;}$Qkc;6^b63rfJ_|-$bSH({T6w2`!SRvsMj92Ac>BJ5Z~wW@)0|L;ip9-lguSPP3wNRkRqRC=wlla'
    'xQMN``PG461u}QlzB9!PAYgtB3kLXxW9b)nwWe~u$)8<r%VQTA>m%OcwpwBmB0z7z4b!>gD~jUA-=A$uX>DyU8M#k!G+uENWGk~y'
    'tZ3^U@SBTLp(c-PE|HU=Gpg%`6qiyc>(MEsUFKb$br8D(mvSa0aLUdW-ioIH0brsKW8|`Yz0}_g{91B1LFr!_JwtL>H25=o`ZM=`'
    'Yy2-5<qk|-!G~iwx@VQN;A=j`e>endA}7#C>_$n51`C|n`jYQ0<OJgNG_xvnD9*a5Z~X$AT*MY~ACgk6DBnpvAJ#%pGQksxwQ4M#'
    'Sem`O_Eaon+8^fddu#`VGpd7+9Yxo>Cb<zZR3PQpI&uUTU!;zHMkMzaYsFqYbKWSd6~z*yjrCERnkajFy*b{6<_D?gQB$LEV)FNf'
    'c2wdEYT}#O#RV%A(@9&3yB|jH7;l8frDblK^hh`rv|QF}WudT&<={z|Q)4bnw!0q^8&GG?Ef0AS6tUoWeaPzKxMIG#kX5ZLn^7Mf'
    'W{AgHjNU<3$c0$L{f*=XoA^LB^?(!&VP?cPn@yEAT>z_*uqoaVlwEh!E{iM{V7&Ko5+qT?^2WxaQcPO-Nq7My^(w_(eZ8dE<vZP('
    'j|$PD9aT3;HN*#&(G*=dMvu>l74`DiA7vz5rkOBSu&GH%VvcTCbWz;I0qXV}$i#j^Gr#2gMbeOf#h%z4xeLTGk-gg?v$+QMPiq^b'
    'bYgd+gX!K%9BC)kGe2|^DKU@*vbw*~WT?^`(}IVL;Ak+}J=ySp20SSFvjc(ltF>&MgNs;#QTe(fLV92v^3b%)tKKKC(AR2-j8+s2'
    'Q5Elz$OuVAEKEyGhKD-zpX!H<Xv)>(nE-@hF~kRH*(Zan6ZK@2sih|l8tl7B6|(9Dj7@q<{Z+96Fp-XxJb62m%jF&fXWan1RnwJq'
    'mNgAz>#TW}#W_m1Z{=CVfFxGK_1+7^ABx%9?`)Y`)7>WpJ|1j&&Eu8HnvZL`-5Z@-8J2~rOGlNAw&Sp3-_-k~JHa%iS#~k;dx)K3'
    'TEB&VCfo?#klsFusm6ONCd$r3UBN897$|XtEBqxhGRRxQ{HlC!;OI*%2Jn-GIO!Pa5d*OUQE6yv!}JPfV|*QYEgWRTI$Y-D%`0Eg'
    '$^E1f1!KI}N#fRVO*3`>((;NeP4Azk1p7fZCxsYB>c<N+TaU><2+S9Ij32|DETXtcs|Tp1OVRy$iy8@%E+Z~I*1>(~Vd*X6(7+^N'
    '85yo3;CSHlNX%E1{)`009raa|#y~gOaz4gk@$O2F&z4#eDx$Tb7v=$RTjRvyKUgt!sp!Hq!dmKGv(-*Dzn5(Iqc*po16PRvQgMrV'
    '2VB5zDCDuJ`Z2oSS-w|SHt0rs=~su01}SMBKR!t@G;~|Q?x-j)!F>`l($rx#Y@sDKQ?atxgZ1kTT!x@<Uq7aiPC0IvznWB{NT{rZ'
    '6oG2cBe=R97v3%tc0$o|UQ*b0G-m#JqNd`Mbb+{<oJgRh`P)<!2{cqoVwZq-(R$FQ0TLj6Tps@|WtP&wjm58T2P!&Vz=8X$)tqW4'
    'E(!%b=I%gbGA-#{eG7HaruSnuO=MW6m@T>XX)NRmfaVEtbB<Rrq^94=6lobrC4%}B*y>*-Duihe*KSQ@6_5nttp_L|tN2DbRdhdJ'
    'QwpJ-2aJMNFd({#Eow?F0DAM>PDv-QapMGkP%1XnSfs1}4)(asd!n~4eMNkG!|SH{a{`E4d4#9I)CpO@c*u$7&fKZpS{j$11$*>$'
    'smOhRL%1GtipR0H*ZMo>3z!n;=hKQS!zym`)Uq(mLP5wxvLup1(Q&&QMj$B&Q7zdaQt0e><2OqFmV%pjLxf<N4HjD(68q~y!*r?H'
    'w2Eq~RbquxTg>vHm&o4_nvo#M=3o{VP^+U$0O-6P7iTo`&ih0pQA8XXFD2PhNRHrl%w$KwU>-Tj6nQ&d&~!KButiJ5GAM?G2!HlA'
    '_5hbn^tFtA-i(mm0#NV%&IsXNL9ohhRcsQRE3Vcx(&IkvG~W_;RmQeVcC%T<u&jy7_c2%lca3R+H?S%S5~ee5R#9TdHGx55a;BI`'
    'C^(O$`l2hwK?Jb=h)9FuWj%~VZ?gL!RLtQ4s_bUwgY=-WDbrwXua`tCH~zwW6SW(A2V{r(5K?T6alW}Dq7hJm171z;r+Gx*ugvDL'
    'o~)|l(z6G?-Vq9Z>Jay*mdO0E`}FpjMF_6rNd9_7F!M%pB|l^uqe8f<G}9=7F=2LYH7O`)#+CuckSEQdRXcwXP<-T(G8CHV@fI70'
    'e$8fwh_#UCYc?C=&jT*A9U%36d?HHz*AJL#6b+*cpd-UBSXMnj(18>I13!@fJ;8GkbG~z$a-q9d$vGSK?PYwm@?3&MwUf2YK@<BI'
    'bLrfe;h8f{bBAVW!n<(+?>+bFI3pVepY~-YzJ0UcRG%*<zRW(~KU1GGC+ME|E@FI;JdTyB{iO!PJmxcDY=uB$PPZ}_(?kX<feZBh'
    '6wI?FfYcR`+24(Qfs3MdFy*>?0}SfmBM3Y&M}UBO`~>$csKnIS#XvFMB27rY;M7oD>J}Rb$g3jWmB+aYnNDByaqJv0X~ImVb2=-D'
    '_dV5J(6vN+p(B>21_(>z#sHS;`@q$pLoB^MNf+*PQA_Bph^iW>VR|ShcgXmLSR;A}ZDCCf0`+*yN`7n4(Gya0!T$EYi(!Y_-QVSg'
    'X4#>g_{)+dSM2E3W9Fs6ipx;XXR@S243?Wq(M2IbKV*9~F4Z9iQh&anhKSTc=20!(hWI~ROKcV>z41p+^`8_$K<m-#iJmSEv}?gD'
    '3At#7JQ`b!5YcSJF<_vg+nWB4QT+m@$2UsJ?tho#9xf8aFCe11W_kKVfzoNT#un@MchF^&gX~y~$Mqs@248_IpA?ym>Gh!j$E_B3'
    '$Pmn5>>AWO-INQ`p~Oarx@OyFLMl@9?k?uyt+V1cCzl?oZZ0kB8d63oO>=wKtm`gFtZ1K$i|NH-5a4n5W_pMeH^BLm<2^tW5UB@7'
    '`WL?(F<hL$@{jmA!usadP(=q=jJte2KZp*JYu3I%Hjfg0qcQkqdq_z*6K>+DJH-1wuSM0CxZ(G;sK}c_hCH4mpBBj+CgezR5ApTb'
    'geRHgQ=Gt(I0`?FzMq~P97Q8wCPN+^)sds{O`eCNXeGlUZpj>v8xxAJRc=!dI=&ElYE(Ij)FR$SO<aX``y_=`sX~q49zN&9o{GB;'
    '8gWTf1*;<fqN!0Ejvw??%fkes*wzY#XX>1%8jLGVdqBMfKe=usr(rariQ!XAD&Ro*0Oj>)=nZQfj`Z_Hzc7<QM*TIl0{O$B@K8-O'
    'bovP`g{V~kvc!{SAV^9VOB71WNl_?;F!1jtw2Fr!ZG2dY^>odP6~PMiE;Hv3JfT0KMw}_}ircbjteIeHFqUUYl@wfEEF@#)&5v&t'
    'UvI~(C&3n^79gUTt_9gefmLqY1EPeT6x(BYq7?R)X_^m63MYv;_*3^G7lnAubIhXX(vihc6(9ST=o)9$v~P;$a9h?=)hI=F|I*o<'
    '{lFD4yTSR-cGSViApZR(tunqVh$cCwqs-&0TJwBtrPz!Dcb+s5y5jw{gIB_XPAqHsNss$MMm**@_hBX2y`y<c5mt%?6#JOFx9S!h'
    'Pzk&JBSkcMHMCkDDMGXRdp{&2td4`k%F#qe{V{T|r0~1gwm>#Lk&MLY3)bRm8O+%FXA;bn7{8b>mReqsSupWgZV@ldAmi+y?mT&v'
    'b9Stg#|85UIJwi@qb2{uF|h&Y@4SjPLbF`UPI0?Jg(zwCL{ncWp0n={ZBLX{%LK{In~t+CP^wu5xF+L8vWIu7%@TlF7>iZQa2GYk'
    ';yQ9e=!wHj?ST9A@X9}@xQ(%8BG$!6(!(nC#o5g+MPe+7H|$rJy<LOC;2)<;x9O5;V6?SWvpsmYuw^0^FR=2TCBqU}@;}r3WRtb+'
    'kX&%Z9gFL!*N3*TX%R0q8a8c?&K+X!h^<h}&h<$fCHQ;scIM50AJn0>XRWfE0w{TRez@$YwiEo}a*mXZUaWr~1Qei3tw=p_)!E<!'
    'G@oS(z$TZw`3lK6Hg14=P4?BOzQ>+>EKXNmPt;S}|IGXs?oGe`?WrZlfL9M0@GS8Qj-L>5x?)}8$LLOYY+onNEt(#*QuKb&l~eYP'
    '<Q`KqoWaQ@{Jw|A@VHTWy{UMUl3u&}RuKy|I6b_`(F6_MX1}711R3%Jvwc57Cx+v98uD)%vk-HtH?0i>XAB!>gugWLqpPY`y=NNS'
    '@^Z5;!A3|j>0G&wPiW^woab_I<HH+wAzB#!vqF#AhTU@CQxGUNieuxu?c?G+5p>)*KXT@<rO{R@8bw9(?;|CV6GZWMCTB6G(pyKx'
    'UZ%^%(c){!4vB3T1YtcM63)<0_3Pm<BwvN?pVumE62s}SxGw?2Jw)8}TN-dihxR7m+&p0Y^{t%ggS43ZGPkZ0m;DL2{V!HJB*V(C'
    'u6-VtZP{VuI%3f_X6NHk)Z@r3P?moom^c8>^@x6WoW>==4G;`lT~refg2|=nBw?$I>dR+z8!9>Kn7o|+L9i9&$MBh;Az-YDGE#OS'
    '2o}3LXGHoG0l~lx)1wl!deYkVR?;$u9!?xfT>R&65L+M?huMRpb44Eu^3B(|8kIqXg^qBJ;pYwCVc6H`Fq>w}33LT!D9{of=)&5N'
    't2NV0CN`X_DfY8%*@EoWf&;l?eKA`3d{(N2&sid>msKXD#Q71pMDC9lDLF^P9A(kctJ&R(ue!=yCiz#f#Jd~biLe;v(0potc@3bF'
    'pGI+v?%4^GDh=kM`3y<@<Fv!lN5b(4T8*8M@!2O*FO2lk*{6AkA}-2$5bGY0p63`EBcj`Fmi_~|0^g!qD=nqQI02PFxUX3?Y2ZU?'
    'SdTe1<s6x!E~L9q#+c|Q23wr1(|ZjfwgnCLOgFb6jH5}(K?n#7F;)O7vwf@Dda&$!ech_oq0-hQ4GB@fe0}pdrELZzD>z&wV45oF'
    'lhA!s#9|JR;-E_%A73b@mG^ainiiS;Ff{zqkUmWhX!HP%78;(L^CkBAf}zED_^4tA(q^I^I#`G`?gwVjL^DJm56n;~oM9`wrJ?Vn'
    '4Oi+r&B0*BvS|+QLF`|AV?B>b91~(el%8i%V2QY!`>A<Q(C<Y`c5~m~%nW+XZM&<LSg`fZeZ3-n!?~&E#w%}=r9DXDM2z>Urwp;V'
    'L@mwP?V}BmGplFVw{>eQ3Shq;IVqiRGXUBC_azqey1u72*Q1IkXy*EciFsTJ8T}~Kmp*6K(rQMik9hS>Z}}{ug%d*Ewpm0GseVW-'
    'Dtg>iL_0kmveIA(<kOumm1+%xQUAumAb7WQFWiTyLBN|zl70Aw4xLn=R5U4@ToP0cY}yf*@64@Ng(O~xUbYt8SN`pB`5`6g37TQ7'
    '#OrHnx?~)+X%xBDfX2DbOXO;-6hCJ2>V}FM-$&UAp6E}DZe;TO7MC)PfwXanTV3XjH9MXME;Ih7)wfP;3lK%rYLkC1Zi}4L5PI~O'
    'a<<zoNRP#2W;-_n{3r&w<I84iO3-wi^liAgePA8%X74b<JVg~1vv%w5j{Fj<xRpYHgsU?IV%pUFM3W)}t1jJn2Uqf~PJln9oOuyz'
    'bjzs8Yr?CRJYrq91FnV?G;P9jIF2D?E)y4yfOTBxW1;A&YTX5Z3e>O374yRi&2^|*aq#C=aJt%L2lwy5ys0=jXz7sV$C)L_cA5-7'
    '=>ix3I=4!pjcYkx6ae(kC&#fqGx22;r0IXfl?Kj~M@*+#bs9UnrA7zOL@-|w3_e5?bY{DrFCM_d5bMpq-x<Clzc$tLsGl=AMYdmV'
    'GRuuRz(??*lOA6?MUnp<fflv7CtQa>g#Z;OF8uRX)@N}eTUUE%2ce}#((oAUiM0O2U;Zza)c+nBvO(~z%xCh-$ar{s1HF_nJTvcS'
    'OcghS+&^BQi^T{R|B=`SN5Zl@h~|ZK8`<NZg#s*tC_3DN63Bv<gTLAXSzH#T7M~YnyeX95zaWcF%%F+?fvlssM}J<804&a7cbRCZ'
    'H#Akn4y&?LMB-KIOzxFDd*D>=2g}4`qm+5RgmK=*o%$4u^o}d8KsU{<wk>C)kR2Z`tDG*oyL$o<!*i#zYM;p;dhk<IMky!R#ZWvU'
    'rwsJS{`!!YLdy`fq<vB$U+H4j+8&_`rVbu@`2!eNLKm_WnBEt~Bi`TXu|P|J4)osXZ%28AnM5;HLM{umPO63P%n{j=`f}UI$c*x`'
    'X7_ApSy3Tb0Ev<w$#^k~vneq2$Qy3lZ?p(&ZKW5FBt?{{$zH(mDDY#Pbp7j=9SlpN7CjHjRcNZ+3tLbQ<A<JJb>}fknu{nwx5bq%'
    'HJfFZGJe|cSk1BywQiaZqvjYAIvkvDBC}YhlL76_W*L02DWA>kbyY^vP%@qhIhHT|QbW{)Vpp5{qf%{zp$04(0wTk!rW-??!ZmfA'
    'RNgqVS?#y^+E&=oFmrx0y*O^;Z0LPGTt?XlAGCfb3>TYJtHIO(4x@Nm50#CM%JOxsaGR%4^@*+l+kg)42?mVN#x?4ekbu%UK6R9@'
    'Ek`1QCCU^jM-Fi(#)UNr8q^jS9u#K~)pdSNk1etX(Ju4==t0?Y7}z;Cb8*yk2$(sbHNPGK{y`_p6M$W8rc8F+1+x>xLLpld$i>bZ'
    '2NYH!3FI(Aitj05Osp0eu$bqoV;*3YuB4o~Oflp3pX;5MFl*u*^!%aA@{hG>5gsQ5UsP=H-wA>K0%oq3+o1*B@wihRa7e+RG%dOR'
    'v%F`U>2Y_4lJ4W{?rusPcFA#tGxUyzQfw!lwK~B}U!(N6*RP2C6au=u%@6i|XlJi=q=#KqZj#F*>cgNiHX!U@^a_*e2`IAN2|RLN'
    '7kcvx&`N|uWS=JTZRqMlv-RU8JS%wW7u-@QBLdfZo_q`3f97x=l3o#^n7e<L1bZ43`BYutZwx`~K6_%<k0T&%Ps@c5PHhYx_DxU{'
    '_aEs7%e}FK-v)%B;+FiOhmVhJdX!_g!3n;Ms>J8rkpJxCeH6r^R^(EBakg~$!xhp|kmM2<(}%AJdvq6%hf-7<uoF{!5Kw}_FObGY'
    'q(|1bQMDcKVMlCie9r~8kMt#*;iN&uKB7GKe0kmIt5Tlm<tYy2alvq0Pl#315LamXIf{^C2^gv#$vh6z9~Cf%+{T4Hr!6E8n+?hn'
    'OoIIccXC&6O&|G4lNmev$+vLO#^O=zRgMm*QI&c+bZ)WvUrEmtg@#HkbG5x4$zK+x42FqU2nX@4KY@~t<32<)u6ICe5!3Z!*50{-'
    '-<Wgwl8V+-F5`&fCqy(x%ZixI^T>y{{@nlSzlM=~lf_h0X~Ji~*>4z$yEakpU#kmh+Zra>d)n9thbSLwi}Uu_JwSx`N;k&tfM#uB'
    '=#V{qp)ho;R5riHRdE~QVQ@ae`%stYKEgZKfhn+uiAb)u1_u_VoA4g*65;4dkVRG+hST;{UYPo$#b2HVE)Dw_4$gdn-fv)>^dqJ>'
    'CVKQqOKP&m=z2<nl_0DY`R>~g11C?$LP(xI<7KMB-aS1M<{HxAcq(JxWNZyHbL6^44~*t^+ttWFHj&uPYeF!3f+&k^j3CH`Wlpoi'
    'Nb^RFI&p*gygrfqBXpV1n3G;74VRWqxE<+N@#nw^H*Nvchw1R3^gv87P5lxWIkX=3U)`~VZrI8UFjv%o44Z7uE0#U2kE~1uvGAL2'
    'C!2U%xdrqy?&o`j85+{RkE^vP6rXpNvKXUmY^fYaI5?}!`Ri+k?IT;N@qF$`I$*83Kc<*)oUwX7A<ri5a_N#ZeqdF``*u5QYldC%'
    'c-~JM$Uh_W-RX@J$6oy3_9mM%%E=~e?zjRC;--(yAiZ9SN==#;<-=`<;1`>q(n7nKVE6MkY=gD9&zlb7hk%>wqjrO^7^>`tvH}q?'
    '&3EL^Q9?IP=YHFQSqKGB+Q9;=qUa<^XTM1wlzPUPJ*hN}KH@cyTN1nrg4+OmsfmY+wIRuJP=ux$IcsXNYlFYn-)M=AO;hU}wIIR|'
    'P&;ytQZ*Rjb0mtw;f9W#+evub$5Bbf&rKK=<u?-B>IRxl<b${@$7M_Dao8sAY+30DMzQXeSDXNhimvr&;H*U;QTIMYog6nSg;~1^'
    'dvLkN&!hA_vZGezW4Qat8N>!MV8&|y1~c55o?;gsI7*+Ig~u(j>AJM%)jhd*j7*G-mM3JF3F+mJZr^$rD>lA48?D8*iW4vtvhEka'
    '=Pb^jzD%RLbk7^Ns+(GuQUtn*o%}Bio!H)oJp`_xCH61+TPUOB4n<y}KUQVy&!1|}CSg1ZE!jBnRwd1MP>&w6Y0FXN_}3R@?rDZ3'
    '7k=>GgeIssh(phwP2FswtLc3~0<(srPZZm`VK3<g6m-enr}p_JWC<6b`+i*f;)S#A^b_dI;OThRx>R8->rr%LMdhn55xs1Ee7ZQe'
    ';15Sh+$Kna?M?OTN#%<jjDh@BzBGb0*Yy`q@{QGjoj5Pk(T)#Ebx-&*9t}LPk0&@+UYfE0H<L>)mgJIS8{^zAW2snku3m1}gt<^k'
    '`u8QC!KtMA4`RGchJq`FJLG&xyHK0a9kQQ4Xc$#oUkym<*z}e^fdkBryU|tV9c)I>MppM@t@yYE<M^?1v|<T#pY2zfOU&<0eZJh+'
    '+~{ZIU%Zm@#xbtHNAd*}?`zUHS=8_=OR}Xd1Vyr=jyVc(v+|ui7V^br?<i`k7%mwk{h53Ji@OE$g`r7*UZ9d)Oq_NSAfckxHu3OL'
    'TrgCO{dK8GeBHIaQD77`3$*+2(LnGR1!Z|%DjG<!yU!;OY_KLawf%>eIyZ3trDw&@!_P8oU^a*mBF(Hv&tirLH^ZDTz82X%W~$5-'
    'I#<)tI!Kt6=&tAoJ>ENtvn>Fgc^j~f$2U1-kc3p({iO|v0K)yUvoH(ii^~p`9J4SjunU4n@XfAT{Uu?rRJmmzyuw}a5rk-I(F(%L'
    '#n)0jt@*^`pegK9%XLbW=v>HSd(OtIWOvxCU3W$WuQ0AV#cdT08-XZ{L|>@GkON_ypXCi3G3;4sfKbI@)M)nEZ9(8feBxiASv^q='
    'o3{-5B3T9#($7~E`d8d^4z{4>g|h(dr2PxGpgivVOvbyw>T*YmZxhWa5m~Rrg})lRr2(0S?1dBE#Sr)l8zDURzn&Irx}&R^+0%k~'
    'S$9vvXcRvK0akTRTwJ_`M?<ntdT{_tRMN#@2%;O25(t!^QL!3Efg^1#EC$M*(wNR?42pVldv}nm5j+N?B270B9oysEAA~lv-&B|3'
    'UBvTP=GS&X0J4KeJS3LviixGR;$HaR)djvyOC{)vA+_q=rvPm(+N!e~X8^yT_0r``ojIiBKm|3KRMIiSyc-_136Rn3xaF_mW5aE5'
    'mgJdBe2XuFV-e}cU@uXU6e2E`Ce+;~Rcdq{^rgLg0BcB@>ta*Xn8O%8c_NOYko`k>#1#7|xeE%Of+(=Ask6dUvCl~dxsoSBOwBco'
    '4S3aXsqBWn22)rd;&+y4sv?qY?SoSchIr_y3$r31-*K3Z+Ek)5?6z*s83GZoi;NF&oi1}b4|<@k5C~js;d@k~A^jZI)YG+yDiL3n'
    'Q?ku);DBz=+^Oj&;2yL3Ea73C$__It^eR=ZL8mHmxP7d_kw^ScfJ?~}Rh|udCPw5q>zesbeUVoQ1I6J>dOVr&Gs|gyOgcO=DbF}B'
    'buC7Y==k**7)+eiGOzYR*MY=$Y+QRW;KDyFhea2<4wE8SUpg_DY#%yT!3Yq-j%<630Hp<?Wl?>i-6dE=+jUjHBvsGEE>}CnT`GDG'
    'cZJ>(jbrt}Obfq@BX4m}8Ra+*5Gj#i<yHoK$3I%vbSvAqO2?zeYW0A-JV3i!w7~jkgRyt~?5PQ%{vIJru_FXZQq^`fs;-z}I5Lk}'
    '$&lljF8~J*l@G!)y`Idsm{3$VYOYL#1{^0tNqk>L33apK(u|6Y4O0@K5E19;ZE{TO32x{(6XSCjCmoze;(LxA(?77)`JUwb>7wZF'
    'fw9o-&T)^F(QKARR&=sS_`0SA$8E_;g(B2xsq%d#u~FBQTtFO!mUH0(U&KZlTfMwSk~XzJ+SL93(54W`U>WCt)<OJ+&n@+mCPPLO'
    '0O+qVKOgBH0kfU1kZRqp*VOgI69|&HNFU&S13sW#(z9tTRp^hy_A)>x5)(Maz5yTfON}Z&OZ1~gd5#3HMTuBmJZAgABSijOA9QNi'
    '6#I<w#7`}PSs#<VG4Z3hI3IS3V+;<U+d7=KNPpGqdGkAk06L<{)O9@XGQ|(~x5L2DK?*>hqe&j-I3Lm>;ptkDtzjKCApRdOBZg=d'
    'QalsN&?!O{+%p$S0pVojb-UOzjDvtgh*QQop|RUExJ?tsr)rXN_Z#to@e@X&Clg&{c0-SNCv!dCA!)4{M<Q&~MG$HqmYJj<wbTtx'
    'D+960f5a+Ya?r?bZ(K)*1o7+nuuN35D}6wkEWgmDl$Vr&mt)*J)zdhlE$DvY4D%7G4m4%!GeI(25{xv?6ma3bo7PuK28g|RuNi&8'
    'n22v{<_x!c){H~i=iN!B8l{14u$JtV;40>L4cY@63iGZ9MA#q#?%G6<)jhGtu(PCCi4|_AO$U`(vg8rA(t8NqRKo-6rpABZqq*66'
    '()|TN#c1~5z^;Xy8n<wSQqWe76a@>V5E08A{h<_GvX-mQC2~B$likBPTQLSW9_D_)p~8WTQIXl#O>(o?@O{=mP##U9|8sKK#(JeH'
    'F=YouFExNSW{uK@l-Q<kL)xNfIo5?kZ9T9ohi4@Gxv1Ut8@a%bo=0w`?uC<7Rm8aS%trfsRpPLz8g%FnHU<Vs$L4VyR36&UGpHEm'
    '%xyv{B|B0MT6nHd<1^tP&X!aX0aVDlXn@W;UrBDp9HPAQPw~2A<pC)t*`rX)??fwV>lk%NxP=@3w&MLt`vUDR-61bPrjwVOohAvR'
    'NTo8Wy%I(-=^q}qT)bfi68&r}nH^B+k6DgW=w4xgIKDJky4f%+Y?V`(Q-a<yxV6Ye1Ie(>wBQ6I=fi#7Ha4Y5>(n)5@)Hng;_L9|'
    'M0&|0RhK7Ug0cl>;Bk0o!P=Y3HVu?ZwMi0HqRYynpolAXL_gMHPS8%zA3%>UwN$=O#L#@jIr&EIErAB4YNy!J%3{KaI@Ir!&6UvX'
    '?m03(hEgYAiFf@BH(1>4{bUv{?lt`7?anUp{~yAf#_>)@nMlEeO+;E(7ox)fI@`_rc!DVty6c+^+oHbKL0FOREy}J*&~<VL;t52V'
    'Vg%(I5$78FM>_)owFJHIepgK?F?_!K0j3O5g09#D{YA)!TSC#)r4>b(!02fup9pj=x}DKFw%tEU|K8qF;t2$<+_3T1@<%vx@Uk?R'
    '<G$cngMs2DL!lFu(1E$&k4qULj?R1Unr@>4TPDI$dr25uvkgjk1-tE1=RJdp$u5$T+h=r9Bpuy~nc1BM$1#Fx`^v9tuwBGnKwMlt'
    'b5!$i+x17CO0*RS?EbqcMbYxmVoFITec+Q4LR78_qI-cg&@i!J*$--wz*>eex6Bv<J<9LzG1#HRSV#->LTVak)5$EEhIs>peE(8;'
    'p;^)k`H&T6w9qM^Lnzk|szs*a(k)&PE_Z!RDfHUdxa>@&ol9|;_ajbqvZLoMZ-xhAW@zloxsW|!v!7Z?1&KxFU$eUiu-dA<_W34q'
    ')_=}S4aG=7`8AGgk!d&m#qJ&x{T`uOs<=lcZ-_Trs`V;47?|FfngxhDYEd~-t}(`+n4#EB2oQyd60NoJ7*CtLqwTJ-+dslkZT&)~'
    'IC4nhdU`)G$FG@NO%}=OV59-5BHadVD=#rk_UB7SKzr>TSTj9!DQfQsZEv$oG=QTOP1?^(iK(I}6?5Vh2v(SV^$Zb_m1lfz&d1*{'
    'EHFieymqgv2F|r7de=CtFzwn8IMI#M3_4BEv706;^2LVumKwHi6$kxra;0~YJ35m=fqC<IXEtY$^<*+BZicnjvd1IeeT4%*Cqf3I'
    'n!L`>TY!7)*g*yC6uT*n#q_cxAP&i%xx+$J1P|@$Qp9Kq4e(6M9eO;2?>Ief5b~h5OjeHw>2U|v^wLzvhvI0H9hPcp2$Ln#(YDMg'
    'nG;Q`SkS-UZP~rMGgVst@<^m?lJFn)qX5x$$2+j(v<q)h8n|s|_hqnq-}E&;^1<c`Y_C*NK%`a9ff*b`iK}Z8CO~tCy4tM<MXqwg'
    'Hv1k4`7nMXDeFT%z@q0CuR=P$c?#Y03TY-VO-8rxpyjL%1ecaBIyE=mXx^DPs{+3XXug99&=F^yJ;P#E)3U%#Y2=R}xTGbKR-Kqg'
    '!Z%_RlV>JYAAJ2^E^}<R0Yzj(m1t&ak&Kmkc?R_0-vT$wX9|PYz}!1`#4_c)aaHK~3C7|`JhFZ*aeu&$%cMhGXY@C2TqA3@i)<k$'
    'M7%timrO~>V$3qRz(pdKbFRd8G=T!GAOJAUwMgL7AcELi09~9ch|5TZX;C6K>3BPT<tPUQf`6WVkdh8w`{|?>_XiDK<b1Z$1+-$='
    'y09Yg2ikHDS@T1UOd2pFDK$SbO+MBHv6}uo@B#w~9yvqm3EC|Kfo#p6(Ak22Q9@5Eo+mAnd}mko3yit*z?Vbr#=jx|@Ua)|Am-7R'
    'Hj1*tdagch3dUz7koE+Q<Ve!I>-hqc%v!8}{16HiUNAl1WgJ)Hsh)>KnNTC`PTCYj0Dc`?-d28>;+Py+cl)Bt{%q?u^<y0P;}_<;'
    '7U~TJpl;5YK>GzT6e&gi*{B`}ouComcM9==sMb9b>qq^tDKu*)s1&x;Cim|5Hss-jjh`dJEBV}A0q*Vw!S$q(J~H9ADuoQXw;4T^'
    '0wNA9#xeN=vd)zCe(A4^bzc_?SoOcLRGhzfyLmULN+`f6#DZ;2_+(7iKQr|z+sTsdO$ub31;TNEeJK&@(|J|~3)rh&M?T8)lbd=J'
    '@0_3~l-HQ`wa0)OMfp3KH&fJnC)L}I?NSRBB}vVX0HqVkRy3OE4U9-niWb=^8ui__kEPHPwxoQI&+3ZONI|V{rnkgq@_4K|2$3%5'
    'c&<}Tv$8RhLrzhM30XA*0{GOGN7Kykl|O>QuWnBh(3_DW$GOZh^@KVqcfoX1r*_oAwi03CI*K##%)S*S<g;Y0N>U$Tip!-IA=($8'
    'mb8$R71brRa2S#aP_dqC&sbmC=aW?Ch7tga@OnfJU&{%XsHp2RU>1c5&Xw^gS|-TSZ|bidhXW*uo6WiyrK!f<L_Ag6pbteSAh7Qb'
    'D$T71lifFA8^8yxc0cIF-pXoSez}=+>Sz7fO)zv-4Zj38ovhRBK@!{+)ufM#oSi{ls7ZH%-$1U3*ERVv$maQ-lPO(@y<*?^&34%;'
    '8GPLo)k5zMo^dkB`#}KU+7!^V$vQrXi4Ii>uKC;Zo2m7rE>xQIboCgxjOkeeSz1|Q>C{KC2J{!KA|Iifg<z|A(T;E+fTMDfccfwf'
    '63u>NFS3uVAQJ(7ZH3C-oKfKfPez5+N>DHekBHS`@e$txdQ{nQCQj<iJa^jk2q(>@D06F~HbL@qG;5Y`FiqpuEDkFY8J4vrU$F<2'
    'CQ#BpKo6;N7_cDP8=*K(Jx3h0kZ7V7w{`(in@&uod(jUfR=TCLj!M-<NM{a8b(#}_v)wS#vC+xx$f!GQ=yB8C?!?91jiGGL43;OO'
    '4O;s2<O%MNJSZlGtaa2hsUbpOAK=ZmU;_h%&T&3yMSmcsW5?*<VQffxrMcuZTz`ZYR=RNEN6)mSfB;7RjMWhgnqA;mg*b>DwDV=z'
    '1kf(zzeB^ra@m~6s$*a%MacN4>W+m*Uv0a>T<%AL9Dga*iY1C0_t5bCj6y9oI7SeDqRB#kXF5*R*+SDF`oAw)Q;f^jnA1<hWi6PL'
    'pL`6(YZ4%uzW{J2K^YGrKf^2uS~2uWKO<R0Lt*D%l2ll>O8F{*kv9?Z+g|5Y!xnPv*YS$csW$j%#oVB(rT~WS-2?#mfj?5D=j|0w'
    'EWCE-KFQkSLTGLwlk@x;1xK!$-@nvnkh<G5mV}>*+G=Dtn+`{|(wc{*4YIK^9{JempaWHqpBN?-m*-76raH;EulwVYYF6lJW=AFN'
    'kAqXknECJcieMA4^7;%}-lY(wS_U?71F;@}&OPSH^q%uiOf~cBXQe=jG=3OYLPbB}FF$QynNje*QNYd|p^4bRIn;Am3JBbjfhoWM'
    '039Id<};Ylq8m;40#!QBkjjkM-wDzMZpf8J0#dBWSB`uccdd-B{>)SV-LoRLIo`;#2c;cFkbT~7fDKG>=ltwJp(`B+^C+{1+@2h='
    '#f?E*;f$U<bDf_|1Cul^o-7r4cW$=qLdk#3WD-vYJAL(RCv{nI;M?mXRj5mLYne~MI=U#wQn#gLQ!Idcu2%=uMJBLm4ba=e82IHU'
    'UzpVEx1~iOlcIGVN^9^qI=aR$B?m^+{u~*)5?Rvua|=kEw>{WIAWHsXF{emSNPZ!~e3L>#@8U8$310pQnE&SVvB?An-LyR%<XCmO'
    '%)`rg-k(&l-L?P%U<x))W+a@ZQ<;9*N1)+*7@HjiUv7HE9V!wmlhpQ_UhJ>K)-x&dV{;qxx9NqVDZ`o-kc(B^$dp0kqD1H%cO>1>'
    '!q0BH5yzAdkLfnu+7rTR$QWAUp(ex>0PZB;n{5I~Qct4@L8u0dTPH&?=`G<WcHH6^g7zDBMxB}25zBl&*$gu`k!>}^dJqSF<UH=x'
    'V#Q24S{W`k@H&olM`C<?lDDp~&^4Z?BQrFbB<DF7H02XH$x~ywSVj=>(#inC7o>{KR050M=#aT2+_EnzvhMp()8yLc&5G}i6dlVQ'
    'NW2MnkGQ5j&lkC0WcKfo=3_{KY{8eBUBHLc_XA1POjvVS924uF$sMxm)F(j&hT%BB))EH0cDx26F$2NG=A;}5F&A+-^QnI}DRbB4'
    'UWsq8WSRG)Vk7vB%01b^Oo3Pmxsi%ntE9u}Enno=0jDFk3vqcEvtV3)lgxueETuC7VK@t|ZA(aXv*1U;+^TPm7ibin+j-5b_~K}0'
    '3e9?Kr_`tZ<{^X84YBg=wJ9)CEj0VbYZ?%^Iv@A5O2T-kWt<+Xa|TpEN$Nvmk*z{A%iS%kV?c^%tMUh?nZh~yt<uZT*V}FYKo6}N'
    '+|-A{BuR@U_JJL`KNT;^lMu3QDHpMZ$@C5Q14K)u=9Ii^x(1+~_Vh^VRv;dGUOZ5cr>bW^mi&=%==7Y))Khr-&px?wOT<eMee(V^'
    'gG5XaQ&6pqmhnl;14qeXB3<^CpHOz1<Zs%5g+M0?pbbadrxr{O?gHh|_=$l_;d<%q=ob`V7b`LU@S)sA)tY~n3L1o%q#0yt@TqeG'
    'ilGjBHT0&0ZZLz;(PvIj)sSP+AA6i-(cGF8LVj0hd2h#mZsd`V%7h*IJTQA@Pa6Af--&qc(wzE^{2~~Rvj^OCjjYn};1HQ(wrb)d'
    '_E|Y*Vua8o4ja!DJl-oAX4Tg2bX6qulQ`7=mISSGn_Wu{t2~3KxRS9W_v?ZoQ#OD-)gjT-wq#XpiJ>_A{EZ_5W|V3fBd0z^yh0o+'
    'hRix8kyoCY8G1C1$dMSPwPEP57r`#fZ5{PC2IsvL^lnf+z!VUw{+nhMh=N8y+N2R1R9B{I0G&EaT%;27H?>Bj@y{v&+CD4wjq?u9'
    'Kw0Yu{o}AiOy1MzvG>wAZVxLdge{4XV5P1hd-XwQ5RU16%eWYIq~a3dr(E9nj>#Gl%>5L19BX_sJ)Yw7cPv3?Qp`Kh-;5Vi$g3pq'
    'egWM~EFX*wbDSruq3tPjQ_MHQeTSfBqD<_XaP2;}Hh0hT$`{sw{fmj+&h8U^Z>SUb6I;_Gpw51Foe;zs#8}*hKL`4_o=#6pu_Yw!'
    'DX_D>J_;<~qNYV*HPcp7zJWW`^Rs@T$;91}6I7nT6e%U>3G18j5sC_n)4#GI!!YVJ{&j8*=1?5uk0%9%tavV_315TN1YzQ(%wSnk'
    'x(#}POj^9nPNVds$dq8l^vur*5TX_Lh0GvLlc(S}u7jAlyQ?<>?kiz91Sa)Q--c0hv07c;;Tv5w$ylG?6Es4~?+ogKme$O{RT~K-'
    '5ylrUJp?$d{EZKE5yMT#wq}AtQ|PUI-(_tn#=eD_Ic($parL(37q$C(MBJ?miNUe59-Vr?`MKw@siBlkCx6LN2CTE|!$$$|6xX_+'
    'V++<$*V9>u&&+M&U!512;%az9^NE|8wKILZiC%DUK@HJAmQk#WLW07>Cj8@ikC_PLKZglUN$i0qO`NskF@|VTK~e9?5Q>uGpj^qR'
    'k@|u0U6+q|LeytrD%KwHqDoeXO!`fc#H@s!x4w~(;)_d7qJ_AQWQNV;eQJLr*r=pVN-Y4=LLhGSSI`gqflAG8)EOp9BR3iESiBIo'
    '2^910Y@6oEL74kBXK|aNp!f;7@khzGQU#;!fTMclo`r)6?)-&d3qK*ZA?y;JU|f|-6<f1eXz`G+927xjy;V^LH0oV>fI(Cv^*gzL'
    'RTjaBlXteKpcOP+<WZ6MeL(8DjF@d`fZUe$EXmEu*lPCk)ciIl7tPY^z4B$d^c96r!W?zf9~t6~{3xiE4#U%(9|lqnyG&o1j}ZsU'
    'kI34^K6gY9AU8$SzOs~Ow9Uzqtt5z~@L7_*(zLBG_gy#t$i;6F?u|bPzMceO8dGV1y;Di)UR8_$sCS7{^cSi0E6Tc+LoQ7PupUE2'
    'lfUF51=3Hx?vfVl%$!IyHG!5fy`MPZV=;_a`8(*>(DLN02zyU(^jO)qkb;ehFB_{(k=?PH-z2#SodfjDXQw9qVX&}rOkPEr4V1Ls'
    'khCebn;!Ezc}*}VBv-uV@!Y0-OE3}2)ev>!CS~T@F@m#*<`P4M93jO)2%}T?jK4X$6S&hRtq{8dA`w@&2|inz9RZW2T9sT&-v{5>'
    '{FMdxM7NvZi@7nRwsZ%<f?mH9x7d3Ez%rS$`mZR%8|5V>Z}y|=i%{<Wh)_PVCIl!YJ6&_wvR+N}BSRqaDL*zkOY0^D8_zIA5y=o!'
    '^8ikP^HBt$m>`1VKL~~M@6A12hzUOoyl1}bnIgMi8%W5+pb$=eUe-*Nc_t>jZa~Qt1V5{j9aS>gkcZ&R_b5=ZX~$yeKHVKMtvk{t'
    '{faw!vNWe=p?H`G`X9;~H2eB%i?JbNJY8O_4)p}B;EW!oG$1|tJS`x{tz!4qX^&OKoQodrcov<izDeG`iLyFftN38+&Gay!IT;Jg'
    '4oEBkA!EPHa)Rd5(?%Vnibq_l^%qjDrU=0|<)fi-l2{JJ0ujKA{5(9l5wY_5RC60!xaO4!f|3P69~qcjU{PTNtNm0YDrjBwImU}e'
    'F4)Om+h=GFh@w1dO{Wc)A=}4O%;EuZ;YCYw{7Q+OO!KoqlF29g_S5`IB8Q}{c#hs>k%S?^w)nu*blFX<W3Kv?O(E3G{W-D6(KDvg'
    'hTvQclDa)i0>ddabyb%>-8`Q-6W4AzIE<?fdeZkVjE9TLNCy5;K^Ci=4tssMe~U><|5f49No8ffSU*8J%-njCxCU|>>amv`j|)bn'
    'TfRP+NQY-Q70Zlv1m<IAFr30WH;j(Y2Z7EAeV+5>wFD9(P-MOI5)eejjjOjt(9MLxmnkA}QpugYPnhR`AO`-~Y>P{WNX&jw5(pn^'
    'pt&9gKGyNhi??NzzZiDZbfAK2hWvMYMxij&5qg}@=YVNKO(#-PURzbYxZi{lEL_&FZvkyEypcY1Njy~m{b$C*Jf2zLO&%Af1hE6('
    '{+w_ij0_9;0Gn{Q<e;2blS+CxVl(wzOP%xm`d}Ed%=r{s8(Pd+ZdnV8Vx7dAdr)-C%ygYc18;J)=}FdE)BHRv9LpmG*&l6`$9th_'
    ';NCi~r=>_KgrLb_0wPWds<v_xqOReT=6Jrd8P9^6n`gsEiHI6HUp^N$6d-7^BagT3p-!$C0GSN3MPklpI0$01okUyYQ<h(&gL91^'
    'h$}V%oGRWaiDe228L78KwM+#*<WuaUR>~MT()3iLqi~3Y80CM?%3v<g9402&FN4n;oQ{?pt@tD`TopIqlMvd{QNms#Cx}ZJMD~^F'
    '<A|rv9RK9smEXq^zsgTg<#i~``NTz<SwykRCPk$Ww(?AoJu=>{qvdrZTzt^yo{3Gb2Rw9{cRnK)CX27+i@*be)wf!DMv~lkq5u2C'
    'E6<)7+(480D_5s9@6E3&-fP!H(r2(H4TTWY`F^75Dzn#Q<Vqo#Xve;s4&v<lprTW<Sr&_(`8vE<52p%kK)Q=&l)_a(&~;XZcA<2`'
    '`A`v9`2_Rlc;9;@CSg=A1@C%Kq(w%27BiJ9zF(!j<ho9fV;n4J=W6X$n!2tbhToVvBx*sg{GBCUoG6v)!JZ&2U|IiHkBe!{rv+xp'
    'Mbb)5nvi;2jBc)Nj<Ur?{$w&TsWy+MQ2B&X6`8=Uq!I)G!~P6t`C3?KC@uVpRYnxX$9Gq7$eOxpM)2Fw!gDNN!L~*f8svWXEY=@T'
    '-8*G{X~LzR_Qfhs(xs<+dB$h4d1Bb}w10@|2_4z#av%j0mC2|5V`*WjU*3rC$PnAG@hZdc*<*vgNDgiEdY&>6*Bk<*UuF$%M0B)Y'
    'm#m=^E17ztE*at#CLQH<$(TuVO1(6|xUA%!*ipU0V5v?KdXY9uLa(%Srza-J;MuDNf=IQQ&V4Qjjjtz7_eFze^j$nYFrH(eoAsLT'
    '+ad$8Ivzv#4dMfHjsDTLsG<WDJ||BQJ^3D{h6w?X244LIa$C~NqjCQ_V1$oF1=yePuW>fP-D(M*P#6%JadTuy-a1B94#vT$6V5A?'
    '{h8>A=qF~S0*Sz-q2AuH1~TqH=$5<wHpn*IzG6)i!obTnV=q0R(nLDC+++bM!P;0dRex-Dq^G2N?&p^tZ+wmJJs+tc+Q#@o`^R37'
    '?{*q-kS?=emg75iUOz4VcPwek)QN{>*0X?H*<a)C#vADilR;4>4$5<wisPL=zJCDmAQol}p&qlVO<8Xk*e;D5V9%sgr&O93!=3va'
    '4*~?Ya_(n%pd5+7JLMUySCn|(*=2BW0B&i>50GL|gDY!E9Cc`pocr9hVHQJJvz$;$kghw$JTAVNq3De9jG1NQ5MRuBb_5iVV?U>A'
    'dbaS<JwOt$qK6+ysk|X&Y(vQ&P?s<EVR9x+epmEkrL3<Os>7b<j%bcT(15W+(lLs*4xJl!y9W={ViZk}d?wV|bbp)s{?Y|1HR#-A'
    'L05=k+5^wyiE(V8mU<*-WWsO)9d0h_7_JF)8*-?{#D>88*4oDuVnV^d^}L~F$DLj|+mE*r7n9K5^_oTm3(}RDUmJ)NjWKF^?ZCk2'
    'B{IuZ9S$lR1e)i8h}dZZyX4%XsCq(KlY()ZtrC^>d)gtpZI4UT#SgyNe7-YOsWby)cE6}Pg5xQFv5-`9DP3^?M)OKqJsDeFZXQv3'
    'o>Y>-RbW7iyJkw;DTtAtj`~Q)*u+eXfPCChInq7oDfyy%9{@AZdCvnAh7LTrp7FVj<%Y>-=1Ny>cY_{SNg7V?T45vYaoOKdod5^('
    'uXI^T+C#}t#H|li#0*Rv;;7`Y`poQ;?$C(1$k{@L+j=#zO$$jhesOL3&Tc!q^$$xDx<DTGkn`8Lv9sq)OEGF2xBStwBO?Oq**$mn'
    '>Ujm@o>c$$Aqi7#fbOFs6mxs`eHsitq9WWiwV<8EAM9Wt>-vcUWpuK+=4*l=EAqXZYGY$V^9p#9aWCA-*oeT%^un7e+b=c*Eq|tq'
    'L<0>vUxw{u6nS0yZ_^lTq(7ddI5`QU;U$$X3yQ>lq<x*U{;b=_{#VvBvIV7EcpL#;Bz8hG%4FmYraq|x!VnZA*%awjj($iDD|zR_'
    'a=3XE+hy2ORA$#Bp&i1I*&m*kXI7_w+s-$yM0rG={Y<keq#G#N5BzQNXjjjS!z+K>@f?xTW0cuc>Lj##AhF&L4k|MwkW#ZjEMzX)'
    'rwmob<J`-KC2pC|2_kM=NVraibDA`5;&xxV4r(dbxxG+B4i$!)-sTXJAyPlN4k!eb4>ghiAe*eE%67bN8_|3Lm2HhHz=t^kKlD68'
    ';jIu7__}YnLcoJQAKsJAjwK=T5M_b^&$c}y_pJue*f0K>RM7Q|vnt8C8X4P#lsN&dx@P|ob@+imNXqYr_YN3w{7yiryHb`yyKX3x'
    'Ajh3kq<?(!%gZ!`Cd;KQpT-exDG@49<4Dvkb3;Q)c-72$N`g{40x});`OOB2SJX)AoLXy>{qI_j+yyZZ4OzO+_Mui0x!xc86ZPtv'
    'TIEnfR8h^=T%GPJc0L@^LYPSPJEVT^<I*!a)+O_uc^C1?(NkIAcodlgmMP`s9Ao?-2YQJS!M(&9a2P&3C#RHZO}JTTu;s|zNqmMx'
    'nmJeI@-h)+{%mmoUJhh+cT|mULdrS8&~0b<E4w`K>As06z0_iJT#?Mku|CfW0ymh=rI;;AX91q<M)JHMWI$DIekez)_=(jmKOo!<'
    '^D_EUACn(xN-FNt?vtEL2kOetvmoO+pZ!#9zc5nAN#Atz^bJq_H>SmiHSX8h({o!SC=T6cqK&~t9Q8J>mPvNh3WcL7J*GR+S<PNb'
    'W}U@XcT9j6u^(|>u`?_7Q581{6<cWz!Q3vOm5ouaa-}q(@!c+FKjvcr9$qgEE5Y@Q9wrW+3NzRV=o*oZ<<-roBPkC{Cah^}8;}og'
    'qfuXX4W?KZtMC)1QLB%ca>#gDyue5L6bs?8`*N1Ihwvadew%)^Ydl)*bY%9-mWw;G`9l9Kst`H8eVilOPP6317O7fccg+!s@LI>?'
    'H3znUuedXi?w)sm^K!K4)_$ikHb%5?@)Wg(<UIM-MB9!A<YB<2U@aC>A`2P;@Tc%z^?^h*HO5;R`hw#L$pe$Vu+Oli%(sBi>3-4G'
    '#Kf%Z+FTO{ejPzLnCBB>-u9>@->WL>MlSMx%-(<}6Z^d_kT_fw?wgIJEraN#l<#y&!b*nX(;uG$J=Vu+2`Xq=z#Ldv%%c<51|u`S'
    '{40y^U*j5ox-DLRgWH!+;MGRyQu2#YJ`|tYuK<%-ei^T_=*TPCe(Q@YiGRa2dbMY3z-|iRx@6r6OMqSmW1zgsM}g2M)@gn^^;d}a'
    'O(vtt?<POAguyWE@QG|Qf!C2L2pUaGYWby96t_6P?yHz1X_d3t)Z|P^Vqcn^(>cZ_{X9k$1B{{xqp#|P#{$Cl4q366URqT-I>pTp'
    'uJP!JX{c!9z+%gJ>D2qBQ=^0Y-%t*IG9xHwbo|JRH4||-e6T5m^!nR(!^ycM>jPRovj%qx1kLblrb>OR`-Krix%d1s$%rt2IIEy5'
    '+CZ)LO+g73Zdrx^m*q-yEh-eu;*>`we4n(DemYrTD`6ILO75QXVAjSKtfZb&7?t!rn;WPLM~!moi`-GlAg#l6Naa{Y%~4QFJgyla'
    '=_F_N>V3~@K8;Wqs5U-(jyRXtF{fp5FOFgS!8z{EFzJiA&BD!WePlF9AmoD^WepJ}O45jwmZR6p&K<%>()PBi=B7HbsPs$_X2aC|'
    '!gHkamLKi<9g^Y&-JO{Pp<y|g#>t3MsH-h=KP4nFHUuZs&o=^ze>!`srH1Z>Im$QT#NT2$48%%D8WhQB2WH8SGxHlM+`xIXNY{f|'
    'M@jXj{IdPxuekHrWotzxT++2#pbG;|e1@%LM7TOB*{)qB=&9lpTee$;T_74~<kEj_*BR@fNdB5;7j<@XlnhO?R#o+zEMwS(_iN%!'
    '=8a<cl&@=6aYhDZm8AYNM3b)NCifpRgYG;zvD8@7=p;s>G{)KN8P`vc^u0GsG-obPXZjLZ)jv<Jr2tNwc5xhFgk~q1#gQws$UGkC'
    'vO&$m#=0hqI}mG&TNA)EB35cvcS-=B4ttqB`)(bMMK{MCnAS)QOn+6i-RL&m7y7HD1`)W8>yS(Y4s33J3Z@OZgmY)Qo5HXJ3k~F`'
    'EpRJ}9o^wE3+e16iqm;<8%7d#0mdTaY`}3+a!}f8(=`it?+>kkW?YjOjU^OzWc)toH^H20Vz{Rc>T2v-H4V9zdQ*gHJ~zjx$PR94'
    '`?c8u%@gzR$aN5);zq1F;spNUT)OY`7LX8bif1*}=Rkx}Ezsq;3k`}m=r<3!;gbME^Yo8zw>gzY&T{}}oI~{X*K556%swcDl3ho?'
    'f{llvSbek8fd()4Z0(MRfYtF4x(4<KJ5xiJ*lA4nlCH)~7kBkhUympGtb3N{=7<CnxA-iLod{3#8rqfbl$}#ll$3O-WQ+el&frFW'
    '`9lY&%x6oaR7d=NQuEcsYs7Hp9Z=n(<N6NbQ6$4FH&fs%ga(f7UcW<4{p^FK=hKqW(57O_ZbFf<cvNY5U<~{iIh2-3s#WQ#;NR8L'
    'w3`OA`Y3r~AQg14g;7{OBk~6FqhuLXQn(nBIs_KV%MYC0lCHY(1V@`_f7vP<^mIwJIBDHB6fKJh3xPX+1`6I~T<lBIG(E$nF{fz^'
    'Eyy_B8Jve)H128Q{rm(bD{+W#-?i9Ha1U_}&CweOTbWv&{hr`ZhBT5U#^jm(93(p<1u+mwrd9FzXD?nLgF(7!>YcOVz&r9UpliKQ'
    '@-x0qtt7bEr6((kUQ*#daUS{0?WkecK)uPbr^Dg%pvX@|5f&@;fu7Mdyf`1ajq@2v!px)uXohThyr!>S?2??1kOop=nE>uj-~Ww&'
    '<@zuUNg;>=o9K0CSf6>;U3nMt5!{-E7TI%GFdl9I_YvGMlRT**2ihSL3m8?_OY*^NgZ#eFnVxP;DfitLKd9K^Fxur!P@(rz2s{OV'
    '(lUStiPJh}?ECRFkvd?UeH=2SZkQO!J1u0k#sYBEKc`e;$K)_|-uRTx$#}AqtKmF<GkxY&G6o2`xdVtCF3wN;at}$6hlIZ01T|n2'
    'Agq3_7IJ>WV5U89Rp_R%f7wneZe0ebe3bqrA;LVKhP}-)zk!YMO`kA!_MQYe8q)=N`su$WV2d5rb*+dfv7=7F!eh7LV45l!v)cwE'
    'w`ACf-3AOR&bNXKLCwLz*`9kBM6{Yw49b_TatKXc7c+NcG*Q=|=jTrLE{gS;WHn$rCV|hsoi@d8K1UfIprIlBU_Jc+qwg|nT2x>f'
    'M@U!8gleXzm;y%)l9ALPd7kNM2!`AZ8<b*L#&&lBAJg(?135J6DHoF27m~Zu*Lr!<Sou=A8`%w6aZ%jr-)StunYqId2OtNTe<ZC$'
    '#;6j@ZpY_|HU>K()dW)^>5EggB`Cv3i8XA^C(ShY^e_ibqA*(M1#6q<?KJ{iRGaauS;i&6&o6sp#0JwtcTXN3E|%R%xIBs-YD<v-'
    'FH|=QE4p*%jVkdNz|6lspNj&ctC^RtkUw~G;ER=t&Dc$pPO=kqU6j((?^y|MU{?&qR%$en>$X$UOkJAJk*rdz(vh{sa%xXrNne#|'
    '%=uVl5FhvFo613qf9rf67X#__Sf9r>gS;<mUMLKQ&};u<t1B_;I5`r-2(uj}RNfC!iTZf3i+ruGvDHra#0jJ=E^58`xgJQO+h1l#'
    'R|Z5>6Em4f*b883)w0VEe&X7~%z6}g*tPt*<dsczc`M17FKKPcOCG!2`FdYUvp(rkCq@wAV+^(T<M+(LC@!N!h9#*qZSyCtL|C!U'
    'II>m8aucz+=cb<OUWUf*?G0up%|5Q)mIumtU<#c#KhZTBfrM&2J2YxT)sV+atX^fgNLG_Sg4~s~l%%K+2>8U!ypvh{dq(2x3G|8M'
    'MR_pJ3+%<&k{pnePD+H_FW9DOw}KNEK|+ifvwtwA`bso3N6vz<s>Sazb+-dO4fc8~9iM4{uo3aaryefu2Ra?e^B?KN5NATlAz^MH'
    '?Jw!Hj~qef!Pt4_6HtAwXwdmY6ZIOC2)~AuyU=29{#ovPB2{SO<nM@Q4z$k4OLjBV7=FAJsf&2ppAG)~!jtj|Mu(hxu(x{tRI*{@'
    'ps;=)SsLQcC{h@H_?c#M!p<K6{}pBI`g^chC+2u9uh5pL1<9N1j<J12iS?1sXoejp<;!E1nLmX+;c|Y4whA9VnT3JVVt)r`dgF*E'
    'a72S{kT~-w5D#;%2fh+?{RtTH?~&+$H4pSijV5oknl#BK5hoAlTq=&~extD7=~XX(;7bQ{zrNa(KCC>6Cc_!DvG*H!PCV%Q>p8Q-'
    '$A|9kN>FDL`nJvc0(=om3mN1^{6Jie(>Z&za`l*UU;p%$B&8r2eo_Hh{tVy4$}AwnZ=~=>!hlA6T7ASc49&{}YpSz{0?qb=S`{Ot'
    'nGsqVRd&GFFnvH=G<4Yzpvz;H(f>H^h$$&~Y`sFZxEvzB{qJ#(F^t94Y9;SXhSQ9BMgl7=X|NJFf3?73cW)l2Y0`*<5vJf{jdcPe'
    ';3CyeNO`3ty4eHcy3)cb{ex1mwr{4fm}2h)J?kR5O9kHJeEQtD8a<KBr=(|frVNL*VC=rN8Pl9!_bqDbIKgW2z?4fIf7tyfwV#AA'
    'J%V%YUzKy39oq|jMA*u?MX8t>=AF27Jzb;>K1WTjiEGYXygLUj(`rFP7X{9jz}zIW8kQ;oWr!*#P4e;K38jT?QeQ&}p2jq32Ph-%'
    'EQ7(34W&&cOZxF)WlCyWh8dcc1^M7Q2lC+OO?!tCcu%N9)GTAAv^E{eS3liVq}(ZJfJND1<5JlJ9j?850!rH*MEj+aJaq|^=(hTE'
    '^jgfq-Kl^;kEKgLUgl)e%0`5!?D;xSRL&<2-ARU1)Y2+xjoK8T7`wKiOUERbd}YU#GB~8HBEP$4k{fENKu`05C;N%{)RWv3H}5;!'
    'e9o$*8?d9aY+#8?)gAAnP!zbZ=f#g4^<L1R@7KcO_?BbBd@ZXbgCnLuzXH&MU);0&M!*Cs8takzjS>$KE`5Qz6KKf^?7#h}*rOY^'
    '593k6WLSiEP<i-iuP93%bWprKmFYX6DEp?4?=&<}dc~kDNKTRQ6b+AO7=%jzz9{$6vZffOHM65M(;~bc&${|1GBWGfJ3lb!iDMF*'
    '#`+FyqPoBv-lmmg%)l<)HU~Xf$YL__@H3+I9Oa|>iIoegm@GfIiUGI?63Q1LC<xyAd9Oji37;vgh{n}GzTa#%X@V8_G%!$B^Uyxw'
    'rr{cvlNrpJsT!;#qR58H#@Cx(x<h@vD`$|jL}CttVlwGoL#f8NVvT$ab-@Fqp6{KB5>0O`8w>F*U{Fu~w7=e2Sl<Ijn=~6JV%luT'
    'z<#r_6%*9Of-)wZwx=ez?dFTfCYCpsG@^i#>@83U-xHe%d*xu|i=bSZ2P&Q)3vEnh`o^fU>Lka$&#QIP#v95&G5DYA;*kSw{S;*#'
    'L?T@8+*p~g?%|!E^q!5<k4icoyPG%(91uw@!SfUgae^6k{?#Ms*q+{VR(Qh0u9SY!hMbKL>joqdBA9o~YzR%M%2DoTY7kw0Y_E}q'
    '^n3!eiRsx&OTXFd12J+}z!8aZh9b&uENU!-%u*=%30bVeb2CDpP1)s`k2jC&CiZlAik9pZ&MwoxNmQl(Ojl<V9?tq^p^4r85Rtw9'
    '(Lxh7){}09Yfo}{KF@sggUF3P-WoPE*fKnqjkp7_l}RxPmKbqEtw#;zY9Z%Lf&<&(o~nrJi?N30&FU#R*u;sZV43$Yn>wO+-L;3='
    'updi%d3&}Nq8!pA12-Im{wMcJ4d&yD-h7ip4MEOqsm=!bq9BTok)V!~hScktY{l4XHX$f0t)Q8G%WOGO`nA9GB0FS1*as_$fa&&i'
    '*qCF_^uULZhFIj5B&c0Y6`9wLU%>$(EOceQb{RRP=^ERVxr8Eheimd6OP`V{W$K`@*~C5dxxS)1uE}JkLq^LLer$jIu?c}T>VooM'
    '9zwFz@oUscUhB+EVmfHVY7Yx%r5!*_R#U2}Ci-C&R~zQ*)}VUphBBg`!e+onrDXpL1uz1FCmw(dOhN0MAvs2g#^r<>U?Er+((>m}'
    'Cfon+d;&MP2k58Tl$Ay?);7f%JJL<YeS}Gw)|4il5WiMBr%kmUh{5y*J(mcaz?bgXC`tDOY4>K0l#nK<aAnqmT4WSR9ME>)fbNC&'
    'paa0uk%NDqpF&`E?W+4(a$p;AuEm@TCb8c+DIk$)SzVYby16JJr9Q>7=0Hs{28FA5e8eb{`I#&OKPlyf?^8`<6lJUzHGkJ@qjAXG'
    ';$<hW2@$zwtfKm6aZe-o{h%cE3BY4y+YC1!^ka`yhS5mRL73WRd>f}{h;WnLdDKw-i{y=CuW|>Em#7OnH(*u!Mv+RS*z>i)D%y<{'
    '0UEhQ=|MC9ywIG^$Y#z=qG7-75{=)4a!fdwRAGWYe&><=#A87ftJ5VNzw<MZ<zVYMTmkJZ5<*6Orrz8%FgJ2wQw7F>Ni+3j@-Gt='
    'qnHC{>R2JOo>Z`Bt||6K?@ruHj7UX(Gol8184P<;8a`{SBVuv;rJJ#aAnvCPl(?1ni_a8LV)_<E6&;xV*(P*{O6Bh?c!o@m(!JtR'
    'Ve*Mzn~sq>o&1|zA%+8Ud@=Ku6v)au1+N;8ZaUnU={}Y@@1v!lMl3egddq}R5vnTeO|sbL<3fQn>ErarIFgA>#tR9oVr<gQ4iH%7'
    'mGO#w{T5tIH+VJKV{~mQu(>^KiUTFIlbYQ@I`o~sZAoy-Va+K^_NP&lW^SP7q(<QS#MX%SN<!Sp!qB>Y4a2E|Lk;O9Xm^C@#2=*B'
    '>14pb{fzmNpNL)K$QdyIGBYdM3Dre&m0AjO`k4XFb7&7>EagAKrmb=%S1jWKTvkd=L#TLW+Lixim@1;RAKdd!PD|%dpkKiyCjZKj'
    'Vy=+Aknc>C^(#|-$Kw!(8fR>_%O*>ajLebq@z^*ibODRT-f>cqoj_c!seF@=kt=`Ud`vs#AWhD1hAr_T+&UiV#51xJR3qBo1E)bO'
    '%-FK>vnU6SK3MuiOxl>FAyFV1CenMlTk~K44#fDXG!tKSX{{*pb2-nY?jZ21<adb!7D~x@oPS344CgfEM;Y@O>BWE7-@YA*4S^KQ'
    'sjA9X#rSU|0;HpItzBY>Iw|CrnMX&gR(cV4-wzXF%e0d$t2-60(Ou7s4zoqmCtlyK%E#-RX9I#O%)+wqi#b|Qv|cHOA1^w%wV!Xl'
    'dP}h9-xL*lh?ZWMV!L5t!C!cdJjSm0`K`xgD|B&ocKS?tJiJMF_AuMPCHA_8xpEbmShAGlx-~@aCF>-mPsZCvg>-XdN(vJ$)V+O@'
    '0}ku?=A)eS=O%MQ&Uoy|8!|@%JhVD^sLcd;w8cF>e70*!x(6L)YflMC93?k32FPG%mg`1*Q?$&F+$KN!k>+olR{^G>jC)FpV&DP*'
    'mJNN?$P*8y_{Npyy6dj>3|wqB>{MzR3o-M=&w&Jj9C;#QjMbJB0%exQH@(~lq}@f>{3`ysr72L;wb>AxR-vZ&r+=1e>SUz_t@NbS'
    ';Ai?3po9!rue6tk)D#Ao18+47=|-w>NW~~yu&Ad!F=A61{Pj;zU2~wY3_s9Fi22-{7YQ2iXrwptB&D&CC*9rtx{-8O=(pUj85s+X'
    'VQ+hyQG9msb@**IGQR8ff?r!n+tmD~!yP1WGzaXjjs#)g-g5lySuu)pmmjOO$h^HLM^hQrP&RKjA5uoPwB=L4Y4{gl*&p(Fs*ee+'
    'ZP=7xdz8w%z9DJcim1N@#t!0KVm+(dFj)O-gf0k}twM~P@awEOBxSKx6oxnPACZ|5d|Gz?#t?NRB?E=>OU2d9F)3#F*pfb@H!hi?'
    '!rzp1UU?7f*Vw~EnZel1AmNEa=Dq!E^x=mI`RBYTX`I7ki@4PyA{xaUv(qm<fJ5$*9{L$_z_CFh)E*R+Sm*ZjK|y58<aCt}3Rdz0'
    'W}0II{78>DB|{}ad1PUavohBXA7S#KZq6hmDuAb@Sds_(I8-2uzqC7P0w5_rpEK~}L^nRN3u*fx=-Bo+mTeVB0iOL2=Bdc7kBgq3'
    'MlT)^MISr{MDqPHz;O^cxB>OYno_h=8l#A=1YM6RWqxx<;%?59LNZvZB5u6-EENRj0~y}yAuzg`h2}#4+JlH9R^~3zEgMowro|qu'
    'Fjy9`rLX(?N9YY$&Eq?x89r#JmFGOn1{xeSk<dCi4(aLT!GC{T?cA59EGj*t<Lo+doblG>=Imz>lc_anHsNFhprw;qSK`-TS6<BS'
    '@^_|mAk5JHhiQbUg^-+bbTDknEnmTtWI6ihD_9N7Fw1X@TXjo-*3!GZ{wNxLyu=+@lt8sin!3b&eI{O$yoHuUy2&HUny_z@RfumT'
    '-hA=hWq`swiY}k8@jdz4D8u^RiGh!rPE+nqdg3aTuYAn*DZ2<%G-<4YoWIJF{<R+^O#tMdq{q*zWY)pBF<%u1>{fKy$yf0RgV9>a'
    'pCQa6?y_ubPc?Qo4(<+euiEqRk4#v&ioiES#D{#U?s!V{Kz#}6>TBcO|DKh|BD;2`3kURal)LtHk&!%7>zn!pCXUcC&wbIE6kj7#'
    '?eLz10G*seW<{i_u9pMCO%63-ea^a=8eq_tGVC9QcJOHSH<gu^@>4rBC6V5w3Q8i1Zf%|OGAtD@HB$V%oij?M^X%Brq$$j$J|O~C'
    '(W?t$1swV$EB8eDaYOrgCR|-b+`ymD$?&x&-(^#N4Lh(G;R!D@fF>mG=?iTltD%iOKDj3vnVnFL*h5kbp6q}xpQfc<cO6YMWR36v'
    'Gi(RDDX9Wtu(9Fc%;#lWNkX&o$5PG(it*ghQImL9WhvvRN!j4Jhb|n&GG_;NlH|~0BNO0!DgwL(&xf-p4VhiGhnw(@p;h)eXUHHX'
    'wnf4?ivA=5&qk#(`=_5rq+3ho82*uv)j!OGPa|QM>kVKLc^9WW2=Wxg@MW7!VlA}wrrV3JPb?M0(bopskN}HKfVK<_*wycEDC9)I'
    'I_Go6V32y<>Dk0<4nq8fE+dF&K`X2V10v%GKIC+(8IUxZvxVzZQBEv3AlJW+7!B~Yyj<<{AG_|gkNSCinQj{{k@K&JvE7PA2Hy-q'
    '-6PlJGPaf3$2Yjd3~F;1y1%8RK=)vN9u{~M@B3G3^iUUeWtI_{Lao!(@(ocG=|%$gF8#wexb_jhd|yk9P!+!L^B3reyX<CEha&?K'
    'SB|kip9?ush_mwOVr06hn);kCF#Czq;<M{VvxC(_hW9GugAJfPmwA%v<<E0|F%I@FE1PH{sWps6{&F^xZ^Qh{GZjmqohqF4)4HTY'
    '^k*K0n;8ZZDFkGKq{2Bh^xcqsGw<!6+>Y}KL0p-SPloD>{^NK(C0ya-*gNCll{gUOaC#p&QNm586*2vTWQsoPwue^Gbz>rt{USEn'
    '*c7AU$fFZt)P}a1)*e6+jM+zd2N-Q`Vy|~eHz#`OD3n*4+r~RmL$fF45IM0zA<s^Z1tpH?a?IXct>bmcJf$Z9UB#;5MHE;5h|0{^'
    'W{ez{lmNHBh<Nrf<{?Z(b11Xq`5v1nI#NG@?uyN*x+23;2<Zb8L)&1}MI}0bRMBiCOc@vqVwv+95v(w6@A)h7ZN=6<%>qE@PRWEc'
    'r03sN0}UNxzWJt+#dbitpNSh7FM%^p&a4_af&t+2oyt2kZtU2`9xt4%T4u!AR9#JzG1`tP@DopwFEMiw7B?s)?^E+P&JS+ZW91h^'
    '9nKu~WHmvM3bC>CO~e;7MApd*3Sa8gC<QsS6N?GnqM$2YnyU{-1fjU~6H~1as0jI1yF8<rpII9d8zb;F)_1nl0=!U0*0_VcO)Rz2'
    'iN5KX(6QiifO$uKPgDVkeKI;BR?iRlfdqK_RZ+=diJUyRMO%`L=k=Di{br%U=Swb`ld`eq+8s)Yp#^gC2?*L9F<H+Sy;5tk%+fz3'
    'QQ4ope|>iulb!UXuQ-**+rQRLN^mOf%QFulyoO=O8A+UD#511wT9(|<R8IYk<3vz!X{#h8+gzXa1kMahu*b|GDRu@D0!lhdAuy#s'
    'jqPgQ=N?Ys@c&jQEVP0D#gie>m}bkWPc6z<e~+hd3JZad-5tj0jvKqp&I}Gqh%Ys@aUeo=Y&)T8&c}`8n*e0bCquyd1sVRAO)j=g'
    '1|&#83d*CI)KYc8Ks;{8vtO4Dy&&O2uZf23y<*^Z^5rNB<3P&vaiU2t9sUfibn-QT!MX*o8{`%;s=k;3Vz^#dp>zdABsLpw8mb+5'
    '))`Exl!gWS?ekaz{syA{l?kBCBrL2x3tL(HT|@lt^e7q!^OFs5cF{*^Pw*Mg5wm6e!j+2(Tdp1U4emDMEQ`Fw#f6>MES%ISMP?`&'
    'BCiF8R0}6aM}U)xwYDN#CGX_Ezu57(5>qREp|jlD<fc@qP_$kWR9E|Y?37-D4z~ta$HX^m;bEhsO)HKVqRnB>_#DqL)>(|aZ&KsP'
    'TuYx-+E<Y4X$6#QU!koaj`I=Y@H>IV{fuE1a10f;Kdc5vYGiIDH;&!&jP(#>Ty;{`v$LR*LF3Z07e&}i%ZeGwK4zQZ%|0wg^7~E4'
    '14B2{ed`C^(9HCjVZ~<XFAUWC7Z<Rr%)-~hTr|Gp6m08jBOOIqXS*AS1)H<9N24YY=|X#mD|LQjceID3mnwtGN)BV2Z|sLKdSDq>'
    'UPB0<cYH$Ev+z{=GhoJi0E%XT?4Dmsh*Pg7c>|{jc7&6qI*Lc>r6`5UW0(aV8(3$jcuzS?2;PXvet?Sow!S!T`ahdQ+naeWAS&`R'
    '*lIq05j8R~$bCLQRq-dK(=Z>R+I0M*@Gh_a11}+tm_Fx+vEbh3xL3Ugyaje<AJAC91+u;LPPGx_MNwXlKvEX^lS#1xw#b}g*fcNC'
    'X;{l~GuL-;U2J+2{H;lg0D)>|ILF1Jjz1Vo_(hqOMOjfZhjPUNSVZKkn<!?=nuWbCT?Y_bqsHGonO+K`<*ZAI=ThR0D3)oZzNV}s'
    'YJ0CBaz=r0n;&J#$zB?6Ljler-bKxc<yx7|GZWM)s~tvk2Jx)r!AM;@-<G1<rCVS5nhPUC(%anqTk`B9R%@^K%<(b1Gh=8ir^w+0'
    '>nGU0s!H&YA9oYgB-3`^L<=7g+M6jZS>#7Ej@@~$E^HTKb@D2HtD8;$Lxo)43w<B_ik>|&@rfbTob=pU`#A2dkNkAoPVpEYB#aS1'
    'TkaeF3GN5Hpc4ikoMIR8-F_2CDNVG{(@i4EsX-oTDpdnc|0wo-Wd*j7cULViUkN7M1oXAs3f9r|gJt~?#gQ->U;ad&c*j#GrHSxD'
    'rx=?OCg=Vm&@Trk)=F<#+H{8#D0M4~{xSCsdXe<qH3<9D?_Z)(R0MWwz_*{?MD87Il(_z9$e%3P*#lPkxHUz0-}|!IAf)37`eL?z'
    'Hp1gFo~<FcYsrS=!(F`JoiSY89=P7cd0EbH)+M=9<>fy$8gVK1*otr|(5lzh`5LU={3aP&9_%=GI>&*bE)$1sjBhFDu6CDukg0<o'
    'll|oQadc#Nwl8=9vztuVw5JB2yPLZWLZUfQG7~_6sK*U?Ept;+6Y`^+oi#J9hoZqAV8XeMC3(ImaJk9M5B}g7%f3BdD+|pe_((q?'
    'Z@~C-+k_F}pSX~~toFehF!$vcNEX<F$((U9QdU8J&R`e$?UURK3G}{Z7rDGRAI=AFibB(~`!yBnaFtB_RFT9;TF%F|B>D3$CW_Fh'
    'LXdp2AP2qR5{P-vFVFv?KCl9@qKHs}?99wZ)WQqfdovS7g1>lP+AC{95TLsAG*^^%NWShm%5!0%k55)2*rMZt{K&p^fd);NJXMsf'
    '2zDy_Z?F+{037Z9ssG5PKRvxFjW#+SZ!Z_GE4+#Fc)xsNfEzAjC%wzTA9zspo+A#LJW!l8Nm*Y{2U0~%iz#Aqjxcbhx<T$3d}kx6'
    '2-8+_o7MH1y$334N?v$P9~O7i{UbX#Mawmc(@f)0*N16L$%J8sR2O&mnLDsn8||rteNwlhUYsL&!$KrXgXu&*LI@Txsa`hS<I1z='
    'W_xB)&mX3e>p=;~mm4FY@sI*HWo#bp5hFCUQ<lyxA5_5Tkc&HCHLiXQ=lCnWNs3%^W{uD6kLC<}cYP<S0x~fEEbj!}(voI^A}1MR'
    'g*cV+;JQj6Wx?O9za{D|_o*gh-)2L#KZl<%xu9^^`2&gMsPGWiopi#$7t79$G-iG#tEgtNy}|sL<J@#YqEmJd+}E61ZJAj#BG>$R'
    '<4t0sQFIFXi6v(W5S34w4Go@>y0w-u#Bwu=Tkrh}eSsl$y8qowN$5N?jnGA7ftk3HwbImYl-sbM=<1F`GI`-Pn%$BumFAcgXoF?k'
    '%@<wXDxZpOGjk=@ek9pWF3|)1=$QFeuKZ`%p#22FKG<@+L`|Ftwd`gRbhff#u_;KN*>1vMG;}hgS=nbYHOhuT!#1{&!09)tbgl*g'
    'CSQ_H3*mA#|6TMiDQx^nk<QDMEjfW0?JS$HoP2`OFvVcr+*{dPMeaNq9o^mVNq*)=_tcdZ>#kxPTLd}af&ZRB!&=Y$4EKosje8Vj'
    'VLE5A>maAkG<Ny@%pzAr?;tq-RLQhw-rZXPh#0kh{S;jKNWXieb+#d$!G2NZ{M9{fKSr9fXbI%X7z~K$b=nP-v5hDz=+#fY<{>#p'
    'R>gj-%pux3{+h|=z7nDtdu|EN@%v9Rk?mwIEHiS+A`2$EA%$cp)EMxro`JSo3BVE}&HN*j2vbIv`4ch<nhLJ*69?+lk`0%ifIvik'
    'R#IfeN|wo5sVQwpc=u=D?77wdSJ=Q?sP+!R6cE8pv3t*vhL-+$A1~@k9^ovZhwM5!{{4Bnohx(y*Nw*G9;Nn!)ME2t(cqFBu!}t9'
    '&`$Xj05GeDwN(OUeaaEm)@70aRQfGBRg4XUVr!V&BR<$>Nfb|gX=M%0Mrzpoq@G84LF?m#QI5riIq&?1YE^~MXDVAH!(U(E6A4}L'
    'lV5X7$&=cWv$+MUv%rQ=tk&Tq;&%3go_HfCw-;naC?uJOE9v^|`Q0r7bF=U%hDH6@`V_weBmG6!r(<K?yxUH6%Y5NHbmSI$5#)?}'
    'nVk|DRNvGQW1>?%|COqfxZvw<*;16~Sva__^aw-oLkIs^voi4BdEhhRBM5PD%RU|y9-|BQ)|Gje`~>i(B*`6%p0jQy3Q@U8LtD&>'
    '*L!5{uwSCkApFI_>>xWjd3Z=a&(mi2gxf#Ydc0P0@&S^Y3O+sVW)zK_`)Zt&_X`NZuyLhnhv422laBO`-|-zg+ao(morq~JB#-jY'
    '9fXea0@xU}(GY?7aKBCwV?jl}ew`v>->@40U>N4Ar#w5XDg<BFLwjI;rl5G#^~VI-)Y>g8NVP1d^bFY<Lg(Hwo=AfT25V!$)&3N6'
    'Z1k6m^snjjf9pDzEVp$Si0<W$GoUDm0N2v{-^b%E6x5j{qgcnbtQJN5>H|OWq}to<7!j2pwNCC2(u401-VE6g6zr}*tz|cPAZyO$'
    'zvB{18vwB1p}If7^8gp=nwzMC)l78xiwGeg!}m)MfW@NI_yuYdznQ;09jI|DK%M=I3QV3UW3xACekPg<4zvI=Hfi>2fgxCrR9>bH'
    'Y6Omza)Z#&R?$F{<gX5Z;~}9by_a(U`8V{HEmIYcJkB|Q30L4)L{UO>e*%ef9Fkg^K7e^rPDPmd6;ic)WH;%E6-rDX<kxB9R`}V*'
    'wS_8Z;4tBtPXLPoJRH8-vZQA|vi%0eY7gRl!v_-N`uKboLXPv8eU;5Uix#_1cv02WIrSS3WqFw=1(h1z%1Ipbwd5_Gt__Z-4m|Q6'
    'KDC@N%z&c;$YHh1v9taYJcpK)3sHVUpjE#CyK%S)-9KPqqR7#fSphccgoCv`s*F=qoK$*RVj5=Td6;W!sn@sZ?ftsMHGuQnKJo%^'
    'lT?&bP-YDnxSu4{c?9ZyKpzPsKCfscCv4mfkN_*@kR8gb#hkL4LS$pxizz`z1^wn}r*o0tnYR=7>VVuAXzLZFBWW%md=Um6o?76K'
    '1T{PiOC%TuRi(SD$-Me6jlE=AEy0moenZKoqY_c)xKMD!|Ejh(<_sYLdfRrxcZK0SFQ4;LlswsRlPXRo$FE>QXPU6Ewe&FB_B}D)'
    'z}@MIQog3APksxm*>K5}T@SY)-5pQ#BVfJm@}@)hh88tK;kLz1Iy`77F56qCc(2ItzDD_{Is<n;{gPP#!VJ?Nc%@3lt??TcG8Bks'
    ')$^U?`^ZC0_exU<KV<XE;u<9UJh8UvOek0b*volZ-Q25e@4xFG8Q&=~fMgKzOZX_Ox}fVi_@ZsomjWq^j??)bQ=<I*NNCg2wzFLe'
    'T4E%|Z_5VJxVvRA?`?$#9*OD8)w(vKJzGFALW>Y(r{_x$mFx}6D2Y+P7~!s|F6kc&YPm^<Gcgsz_97G5AK8G7^Tcm*$E}{9jt6j6'
    '$QExq2Ao14h4QxIlt*1PxYdP2W+W=$Dw87vkcUtUaL~fH=DDN>k!yLYT}0}}ZpFBxTWk;(k(X~1a#-0sl9#iv2^V#hLgEtF^U>B?'
    'X<B&;f}*QFbIAWkE+Qj7VGA^1rn!UaQ{eXZD_aqobeE{VuvQQW0LnhCL-DFXqHo+&68LK{*lwK(bUl>>eIi|(5x{INA&d<`QN~&g'
    '8OWW0Q<07?8>LIc_DBya8)EnJ^nJ+C5}iSZF%mHxxt0`uKb9a-t%Z@u!<ZS)FwmH+i+TdF|M<Kc=M5*z3Oe-1=*f-7Qp-m8>{BPQ'
    'U7v#>N_0TOu6FiA@(6X?`$Ih4_`{B0F|2?L-9ry0?1G!78%#o9ztE1CJ6C8i&^pl-e3=*;*SNsXZy<;F;YrbrUqT`h)h);=yPIg('
    '?55K@<!Vd_kpcM7!6aKS`}W^$wE2sA(nt>KhWRCe7BP0hwW5Nv`f39S-~ISKxZZf|dUr;rANE-*x@&?C%JY@i5<Ih#Bi6-;?C=y{'
    'oqIfzuUQ7FhS=#FGc`koNeeb+o3CvVBh9*Jx$F+5fsl^juLRN);}^3nTkH*5!FVxN=R_e7XRosc*B6gahXz*Y9qU302cAdYMIs5U'
    '6eQQooEJ9~bxJcOaF9?}lvJ$_FfqqXY4{C~oHO}P#ZKUWiP!7v*GmBUb5jeENvlgb1-QLf@)BMPbgymtR?7SAk-$y;)JK3a{2x0;'
    'KPN^b02|I~6U8>$Csm+Cv5hqrWn>3tjIe&<f(MN$KoKx4hirxlpr6BL42fJD0)F-&&quPd%&eRUJit%kwplwb@z_a5bnbX2l^}*k'
    'SH&(`Cjj3-;#B68G-ak--fn;75e$>CT#r|h^}{Y32BIhA@=ZoEoT8>;Tr!)s#74ei*yhujglLY8>+U`gL_L<*+@EMXLp*l0ngy|!'
    '@NjLg&~+XR(?PrL>9w~McZf2+K#5Inko3-tmYQ;?&swrUKm(rW`S>F#mJ!zFVW}>fNN9lpW~<qm*bAca*6T}-Jew!3J|hDiDWJQ_'
    'n-Z0!49_0GX$z%}b(SJ02(I^X)(X97vB?{bkrWiK5U-Y#fN61-1W>=a=L~RJ6i9H@m%y~ZiN>3|IPpx}EJA(`2sF<i-B(9F0etK7'
    'vx#SIsao_`5~yA#{JnZ%TZrYfoL-A;aZZ{IG)O86)Ptvq=Sf8oxIudbU|P#2F&m11$=42N9K*gQIKC5euBsPOs2}csdecxzp}%0l'
    'csR#?PHy<~gHG8EsQMi~xqLn;|KIO)i;*kvI&Y6Dzdpp$;!7;SxkABTRPp{*8)FHy-fF^lZnC6FPy$KM3C@4%BT*~N+eV}C;Sz&6'
    'Pqp_@Z7i*;y4_p#25H-9?&wf+h^ToxaBYAw_n;&+hkC2%z@H&5tIh3^;=PJky?uV+k(dFUr^igyK@5~rpc}s%_bRyK)J~oYs{%nF'
    'EKFJ32w~oG{;l7w4SxZN);&1;kaBG31@D-@cR;rr3y0NzB$fx|uelV3q?zsbwJ)VuL^_9weTk-sR8~*>HdBf~iw5QV;%I0N4H>fG'
    'HfPUc-bHNmM1Io%Sp#}dmDM;z!r@|4WA4WkC*f=*Wb1XZ2@?;__jaR*w2$ydrdO8*+!hYt_&kmG)HId889g=r{SW!mH(~'
)

if __name__=="__main__":main()
