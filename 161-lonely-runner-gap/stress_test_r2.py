#!/usr/bin/env python3
"""Independent, deterministic adversarial checks for the round-two proof."""
from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, lcm, isqrt
from random import Random
from functools import reduce, lru_cache

RNG=Random(16102)

def hj(u,v):
    return max(u,v)//gcd(u,v)

def D(t):
    x=t%1
    return x*(1-x)

def qpair(a,b,d):
    def B(x):
        k=x//1
        return k*x-F(k*(k+1),2)
    return 2*(B((a+b)*d)-B((b-a)*d))/(a*b)

def sweep(V,d):
    scale=lcm(*V)*d.denominator
    pts=defaultdict(int)
    for v in V:
        h=scale//v
        for j in range(v):
            pts[int((j-d)*h)%scale]+=1
            pts[int((j+d)*h)%scale]-=1
    active=len(V);start=0;free=0
    for end,change in sorted(pts.items()):
        if not active:free+=end-start
        active+=change;start=end
    if not active:free+=scale-start
    assert active==len(V)
    return F(free,scale)

def speed_check(V,circle):
    n=len(V);x=F(1);ss=F(3,2);d=x/(2*n)
    cap=tot=F(0);hs=[];ws=[]
    for u,v in combinations(V,2):
        a,b=u//gcd(u,v),v//gcd(u,v)
        w=min(1,F(4*n,3*b),F(7*n*n,18*a*b))
        diff=qpair(a,b,ss*d)/ss-qpair(a,b,d)
        err=n*n*(diff-4*(ss-1)*d*d)
        assert err<=w
        assert err==n*n*((D((b+a)*ss*d)-D((b-a)*ss*d))/ss-D((b+a)*d)+D((b-a)*d))/(a*b)
        cap+=2*w;tot+=2*diff;hs.append(b);ws.append(w)
    z=sorted({F(0),F(1),*ws})
    mass=sum((v-u)*2*sum(w>=v for w in ws) for u,v in zip(z,z[1:]))
    assert mass==cap
    if circle:
        g=sweep(V,d)
        assert g>=1-1/ss-tot/2>=F(1,12)-cap/(2*n*n)
        if 64*sum(h<=64*n for h in hs)<=n*n:
            assert g>F(59,1024)
            assert sweep(V,F(115029,100000)/(2*n))>0
    return circle

def test_geometry():
    cases=set()
    for n in range(2,10):
        for v in combinations(range(1,11),n):
            g=reduce(gcd,v);cases.add(tuple(x//g for x in v))
    for j in range(850):
        n=RNG.randrange(2,13)
        v=sorted(RNG.sample(range(1,140 if j%2 else 390),n))
        g=reduce(gcd,v);cases.add(tuple(x//g for x in v))
    for n in range(2,10):
        cases.add(tuple([1]+[1009,1013,1019,1021,1031,1033,1039,1049][:n-1]))
    for i,V in enumerate(sorted(cases)):speed_check(V,i%3==0 or V[-1]<=10)
    for _ in range(2500):
        n=RNG.randrange(2,10**5);x=F(RNG.randrange(90,121),100)
        a=RNG.choice([1,n,2*n,10**12+39,RNG.randrange(1,10**9)])
        b=a+RNG.choice([1,n,2*n,10**13+11,RNG.randrange(1,10**10)])
        f=gcd(a,b);a//=f;b//=f
        for m,k in ((3,2),(5,4)):
            s=F(m,k);d=x/(2*n)
            e=n*n*(qpair(a,b,s*d)/s-qpair(a,b,d)-4*(s-1)*d*d)
            assert e<=min(x*x,2*F(m-1,m)*n*x/b)
            if m==3:assert e<=F(7*n*n,18*a*b)
    print('Exact geometry:',len(cases),'distinct configurations and 5000 large-pair checks',flush=True)

def prime_factors(x):
    out={};p=2
    while p*p<=x:
        while x%p==0:out[p]=out.get(p,0)+1;x//=p
        p+=1
    if x>1:out[x]=1
    return out

def graph_maxima():
    # Exhaust every nonempty pair of vertex subsets and every compatible set of
    # fixed coordinates. Store F^48 exactly for q=49/12 and sigma=1/48.
    for _ in range(70):
        n=RNG.randrange(3,6)
        vals=RNG.sample(range(1,45),n);fac=list(map(prime_factors,vals))
        ps=sorted(set().union(*fac))
        u0=RNG.randrange(4,38);s0=RNG.randrange(4,u0*u0+1)
        edges={(i,j) for i in range(n) for j in range(n) if i!=j
               and hj(vals[i],vals[j])<=u0 and vals[i]*vals[j]//gcd(vals[i],vals[j])**2<=s0}
        if not edges:continue
        subs=[tuple(i for i in range(n) if mask>>i&1) for mask in range(1,1<<n)]
        best=0;node=None
        for I,J in product(subs,repeat=2):
            ed=[(i,j) for i,j in product(I,J) if (i,j) in edges]
            if not ed:continue
            plus=minus=1;fixed=set()
            for p in ps:
                vi={fac[i].get(p,0) for i in I};vj={fac[j].get(p,0) for j in J}
                if len(vi)==len(vj)==1:
                    d=vi.pop()-vj.pop();plus*=p**max(0,d);minus*=p**max(0,-d);fixed.add(p)
            a=len(I);b=len(J)
            f=F(len(ed),a*b)**196*(a*b)**48*F(a*b,n*n)*F(plus*minus,s0)**48
            if f>best:best=f;node=(I,J,ed,fixed,plus,minus)
        I,J,ed,fixed,plus,minus=node;a=len(I);b=len(J)
        for i,j in ed:
            g=gcd(vals[i],vals[j]);X=vals[i]//g;Y=vals[j]//g
            assert X%plus==Y%minus==0 and F(X,plus)*F(Y,minus)<=F(s0,plus*minus)
            assert F(u0,plus)*F(u0,minus)/F(s0,plus*minus)==F(u0*u0,s0)
        for si in range(1,1<<a):
            A=[i for k,i in enumerate(I) if si>>k&1]
            for sj in range(1,1<<b):
                B=[j for k,j in enumerate(J) if sj>>k&1]
                mu=F(sum(i in A and j in B for i,j in ed),len(ed))
                assert mu**4<=F(len(A)*len(B),a*b)**3
        for p in set(ps)-fixed:
            pairs=[(fac[i].get(p,0),fac[j].get(p,0)) for i,j in ed]
            for (x,y),cnt in Counter(pairs).items():
                ai=sum(fac[i].get(p,0)==x for i in I)
                bj=sum(fac[j].get(p,0)==y for j in J)
                assert F(cnt,len(ed))**196*p**(48*abs(x-y))<=F(ai*bj,a*b)**147
            levels=sorted(set(fac[i].get(p,0) for i in (*I,*J)))
            k=next(k for k in levels if F(sum(fac[i].get(p,0)<=k for i in I),a)+F(sum(fac[j].get(p,0)<=k for j in J),b)>=1)
            dist=sum(abs(x-k)+abs(y-k) for x,y in pairs)
            gap=sum(abs(x-y) for x,y in pairs)
            assert 1000*dist<=3415*gap
    print('Exact maximal-subgraph, median-cut, coordinate and budget checks passed',flush=True)

def packing_and_cuts():
    for _ in range(2200):
        P=RNG.choice((2,3,5,7));M=RNG.randrange(P+1,36)
        A=RNG.randrange(3,130);B=RNG.randrange(3,100)
        ps=[p for p in range(2,P+1) if len(prime_factors(p))==1 and p in prime_factors(p)]
        R=[x for x in range(1,max(A,B)+1) if all(x%p for p in ps)]
        fam=[]
        for i in range(60):
            c=RNG.choice([x for x in R if x<=A]);d=RNG.choice([x for x in R if x<=B])
            if gcd(c,d)==1 and all(hj(c*y,d*x)>M for x,y in fam):fam.append((c,d))
        im1=set();im2=set();rough=[]
        for c,d in fam:
            if min(c,d)==1:continue
            pc=next((p for p in prime_factors(c) if P<p<=M),None)
            pd=next((p for p in prime_factors(d) if P<p<=M),None)
            if pc:
                key=(c//pc,d);assert key not in im1;im1.add(key)
            elif pd:
                key=(c,d//pd);assert key not in im2;im2.add(key)
            else:
                assert min(c,d)>M;rough.append((c,d))
        assert len(im1)<=A//(P+1)*sum(1<x<=B for x in R)
        assert len(im2)<=B//(P+1)*sum(1<x<=A for x in R)
        a=[RNG.randrange(-8,9) for _ in range(4)]
        b=[RNG.randrange(-8,9) for _ in range(4)]
        weights=[1,2,3,5]
        pos=lambda x:sum(w*max(v,0) for v,w in zip(x,weights))
        neg=lambda x:pos([-v for v in x])
        length=sum(w*abs(x-y) for w,x,y in zip(weights,a,b))
        cost=max(pos(a),pos(b))+max(neg(a),neg(b))
        assert 2*cost<=pos(a)+neg(a)+pos(b)+neg(b)+length
        W=RNG.randint(20,100)
        accepted=sum(max(pos(a),pos(b))<=F(2*i+1,2) and max(neg(a),neg(b))<=W-F(2*i+1,2) for i in range(W))
        assert accepted==max(0,W-cost)
    print('2200 two-coordinate sieve injections and shared-cut tests passed',flush=True)

def test_operator():
    for _ in range(1600):
        P=RNG.randrange(2,10);U=RNG.randrange(1,60);V=RNG.randrange(1,60)
        S=RNG.randrange(1,U*V+1)
        coords=[1]+list(range(P+1,40))
        def randpoint():
            c,d=RNG.choice(coords),RNG.choice(coords)
            return RNG.choice(((1,c),(d,1),(c,d)))
        points=[randpoint() for j in range(18)]
        for (c,d),(f,g) in zip(points,points[1:]):
            if c*g>U or d*f>V or c*d*f*g>S:continue
            if min(U,V)<P:
                assert (c==g==1) or (d==f==1)
            if U>=P and V>=P and min(c,d)==min(f,g)==1 and (c>1 and g>1 or d>1 and f>1):
                assert F(c*d*f*g,S)<=F(U*V,S*P)
        # Discrete Schur estimate with any positive trial weight.
        rows=RNG.randint(2,8);cols=RNG.randint(2,8)
        edges=[(i,j) for i,j in product(range(rows),range(cols)) if RNG.randrange(3)]
        ax=[RNG.randrange(1,10) for i in range(rows)];by=[RNG.randrange(1,10) for j in range(cols)]
        row=max(sum(F(by[j],ax[i]) for ii,j in edges if ii==i) for i in range(rows))
        col=max(sum(F(ax[i],by[j]) for i,jj in edges if jj==j) for j in range(cols))
        assert len(edges)**2<=row*col*rows*cols
        keepi={i for i in range(rows) if RNG.randrange(3)};keepj={j for j in range(cols) if RNG.randrange(3)}
        kept=sum(i in keepi and j in keepj for i,j in edges)
        assert len(edges)-kept<=rows*cols-len(keepi)*len(keepj)
    print('1600 ray orientation, Schur and induced-edge checks passed',flush=True)

def analytic_stress():
    # The Sobolev summation identity, including signed data and zeros.
    for _ in range(1000):
        v=[0]+[RNG.randrange(-15,16) for _ in range(RNG.randint(3,19))]+[0]
        if not any(v):continue
        A=sum(x*x for x in v);dx=sum((y-x)**2 for x,y in zip(v,v[1:]))
        w=[F(x*x,A) for x in v]
        g=F(-1);trap=F(0);parts=F(0)
        for i,x in enumerate(v):
            nxt=g+2*w[i];trap+=w[i]*(g*g+nxt*nxt)/2
            if i+1<len(v):parts-=(v[i+1]**2-x*x)*nxt
            g=nxt
        assert trap==F(1,3)+F(2,3)*sum(z**3 for z in w)
        assert parts==F(2*sum(x**4 for x in v),A)
        assert max(w)**2<=F(dx,A)
        assert 3*F(sum(x**4 for x in v),A*A)**2<=F(dx,A)*(1+2*F(dx,A))
    # Nonzero both-missing edges at genuine primes larger than 32768.
    for p in (32771,65537,1048583):
        assert all(p%d for d in range(2,isqrt(p)+1))
        for _ in range(300):
            k=isqrt(p)+RNG.randrange(2,1200);t=F(1,k*k);sq=F(1,2*k**3)
            mu=(1-2*t,t-sq/2,t-sq/2,sq)
            assert min(mu)>0 and sum(mu)==1
            prods=((1-t)**2,t*(1-t),t*(1-t),t*t)
            for i,(v,z) in enumerate(zip(mu,prods)):
                assert v**196*p**(48*(i in (1,2)))<=z**147
            assert sq**49*p**72<18**49
    # Positive mixtures of anchored boxes may be integrated using only their
    # rectangle counts. Exhaust tiny point sets so singleton boxes matter.
    for _ in range(600):
        pts=set((RNG.randrange(1,12),RNG.randrange(1,12)) for i in range(15))
        eta=max(F(sum(c<=x and d<=y for c,d in pts),x*y) for x in range(1,12) for y in range(1,12))
        boxes=[(RNG.randrange(1,12),RNG.randrange(1,12),RNG.randrange(1,8)) for i in range(9)]
        left=sum(weight*sum(c<=x and d<=y for c,d in pts) for x,y,weight in boxes)
        assert left<=eta*sum(x*y*weight for x,y,weight in boxes)
    print('1000 Sobolev sequences, 900 nonzero prime-tail models and 600 rectangle mixtures passed',flush=True)

if __name__=='__main__':
    test_geometry();graph_maxima();packing_and_cuts();test_operator();analytic_stress()
    print('PASS')
