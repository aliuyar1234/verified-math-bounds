#!/usr/bin/env python3
"""Independent finite attacks on the round-three estimates. Standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm
from random import Random

import verify_r3 as cert

rng = Random(16103)


def B(x):
    k = x//1
    return k*x-F(k*(k+1),2)


def pair(a,b,d):
    return 2*(B((b+a)*d)-B((b-a)*d))/(a*b)


def height(r):
    return max(r.numerator,r.denominator)


def circle(v,d):
    scale=lcm(*v)*d.denominator
    endpoints=defaultdict(int)
    for speed in v:
        step=scale//speed
        for j in range(speed):
            endpoints[((j*d.denominator-d.numerator)*step//d.denominator)%scale]+=1
            endpoints[((j*d.denominator+d.numerator)*step//d.denominator)%scale]-=1
    active=len(v)
    free=prev=0
    for end,change in sorted(endpoints.items()):
        if active==0:
            free+=end-prev
        active+=change
        prev=end
    if active==0:
        free+=scale-prev
    assert active==len(v)
    return F(free,scale)


def circle_tests():
    vsets={v for n in range(2,7) for v in combinations(range(1,10),n)}
    for _ in range(160):
        n=rng.randrange(2,10)
        vsets.add(tuple(sorted(rng.sample(range(1,100),n))))
    for n in range(2,11):
        vsets.add(tuple([1]+[1009,1013,1019,1021,1031,1033,1039,1049,1051][:n-1]))
    for V in vsets:
        n=len(V);x=F(1);v=circle(V,x/(2*n));s=F(3,2)
        qsum=F(0);count=0
        for u,w in combinations(V,2):
            c=gcd(u,w);a,b=u//c,w//c;count+=b<=64*n
            qsum+=pair(a,b,s/(2*n))/s-pair(a,b,F(1,2*n))
        assert v>=1-1/s-qsum and 4*n*v>1
        if 64*count<=n*n:
            assert v>F(630289,10**7)
            assert circle(V,F(119018,200000*n))>F(986,10**9)
    print('Exact circle sweeps:',len(vsets))


def geometry_tests():
    mix=tuple(cert.pareto_grid(*cert.MIX))
    gain,c0,cb,cab=cert.geometry(mix)
    table=cert.budget_table(mix)
    for _ in range(3500):
        n=rng.randrange(2,7000)
        a=rng.choice([1,2,rng.randrange(1,3*n),rng.randrange(1,10**10)])
        b=a+rng.choice([1,rng.randrange(1,5*n),rng.randrange(1,10**11)])
        g=gcd(a,b);a//=g;b//=g;d=F(1,2*n);q0=pair(a,b,d)
        err=n*n*sum(w*(pair(a,b,s*d)/s-q0-4*(s-1)*d*d) for s,w in mix)
        assert err<=min(c0,cb*n/b,cab*n*n/(a*b))
        if err>0:
            j=min(len(table)-1,int(err*len(table)/c0))
            b1,a1=table[j]
            assert err*b<=b1*n and err*a*b<=a1*n*n
    for s in map(F,['4/3','5/4','7/5','8/5','3/2','5/3']):
        for n in (100,10**4,10**6):
            a=1;b=2*n*s.denominator//s.numerator+3
            d=F(1,2*n)
            e=n*n*(pair(a,b,s*d)/s-pair(a,b,d)-4*(s-1)*d*d)
            assert 1-F(10,n)<e<=1
    print('3500 independent rational pair and slab checks; sharp families at six dilations.')


def factors(v):
    a=Counter();p=2
    while p*p<=v:
        while v%p==0:
            a[p]+=1;v//=p
        p+=1
    if v>1:a[v]+=1
    return a


def graph_tests():
    # r=7/10, sigma=1/11 and q=40/11. Maximize F^11 by exhaustive search.
    for _ in range(70):
        n=rng.randrange(3,6)
        speeds=rng.sample(range(1,60),n);fac=list(map(factors,speeds))
        P=rng.choice([2,3,5]);U=rng.randrange(4,35);S=rng.randrange(3,U*U+1)
        graph={(i,j) for i,j in product(range(n),repeat=2) if i!=j
               and height(F(speeds[i],speeds[j]))<=U
               and F(speeds[i],speeds[j]).numerator*F(speeds[i],speeds[j]).denominator<=S}
        if not graph:continue
        sets=[tuple(i for i in range(n) if mask>>i&1) for mask in range(1,1<<n)]
        ps={p for d in fac for p in d if p>P}
        best=0
        for I,J in product(sets,repeat=2):
            E=graph.intersection(product(I,J))
            if not E:continue
            fixed=set();div=1
            for p in ps:
                ai={fac[i][p] for i in I};bj={fac[j][p] for j in J}
                if len(ai)==len(bj)==1:
                    div*=p**abs(ai.pop()-bj.pop());fixed.add(p)
            ab=len(I)*len(J)
            val=F(len(E),ab)**40*(ab**11)*F(ab,n*n)*F(div,S)**11
            if val>best:
                best=val;winner=I,J,E,fixed
        I,J,E,fixed=winner
        ab=len(I)*len(J);ne=len(E)
        for A in sets:
            if not set(A)<=set(I):continue
            for B0 in sets:
                if set(B0)<=set(J):
                    mass=F(len(E.intersection(product(A,B0))),ne)
                    assert mass**10<=F(len(A)*len(B0),ab)**7
        for p in ps-fixed:
            cells=Counter((fac[i][p],fac[j][p]) for i,j in E)
            for (i,j),v in cells.items():
                a=sum(fac[k][p]==i for k in I);b=sum(fac[k][p]==j for k in J)
                assert F(v,ne)**40*p**(11*abs(i-j))<=F(a*b,ab)**28
    print('70 exhaustive powered graph searches, with all compatible large-prime fixes.')


def star_tests():
    for _ in range(1100):
        E=rng.randrange(7,15);H=E-1;ps=[2,3,5,7]
        bins=defaultdict(list)
        for _ in range(28):
            N=D=1
            for p in ps:
                x=rng.randrange(-6,7)
                N*=p**max(0,x);D*=p**max(0,-x)
            ratio=F(N,D)
            if N*D<=2**H:
                key=('short',N.bit_length()-1,D.bit_length()-1)
                bins[key].append(ratio)
                continue
            headN=headD=1
            stop=False
            for is_n,number in ((True,N),(False,D)):
                for p,e in sorted(factors(number).items()):
                    for __ in range(e):
                        if headN*headD*p>2**H:
                            stop=True;break
                        if is_n:headN*=p
                        else:headD*=p
                    if stop:break
                if stop:break
            A,B0=N//headN,D//headD
            assert stop and headN*headD<=2**H<headN*headD*p
            if A>1:
                assert p==min(factors(A)) and headD==1 and headN>F(2**H,p)
                key=('n',A,B0)
            else:
                i=N.bit_length()-1
                assert B0>1 and p==min(factors(B0))
                assert headD>F(2)**(H-i-1)/p and headD<=2**(H-i)
                key=('d',i,B0)
            bins[key].append(ratio)
        for vals in bins.values():
            assert all(height(u/v)<=2**E for u,v in combinations(vals,2))
    # A rough unit can repeat across the full graph and still be unique per near star.
    anchors=[F(2)**(15*i) for i in range(12)]
    units=[a*2 for a in anchors]
    assert all(height(u/v)>1024 for u,v in combinations(units,2))
    assert all(sum(height(u/a)<=4 for u in units)==1 for a in anchors)
    print('1100 signed small-factor star partitions and repeated global unit example.')


def arithmetic_tests():
    for _ in range(1200):
        e=rng.randrange(3,10);M=2**e;half=2**(e//2)
        assigned=set();stripped=set();fam=[]
        for __ in range(65):
            c,d=rng.randrange(1,1000),rng.randrange(1,250)
            v=F(c,d);c,d=v.as_integer_ratio()
            if min(c,d)==1 or any(height(v/w)<=M for w in fam):continue
            fam.append(v)
            def classify(x):
                part=1
                for p,j in factors(x).items():
                    if p>M:continue
                    for ___ in range(j):
                        if p>half:return p,True
                        part*=p
                        if part>half:return part,True
                return part,False
            n,N=classify(c);q,Q=classify(d)
            if N or Q:
                key=(1,c//n,d) if N else (2,c,d//q)
                assert half<(n if N else q)<=M and key not in assigned
                assigned.add(key)
            else:
                key=(c//n,d//q);assert key not in stripped
                stripped.add(key)
    for z in range(2,65):
        def mob_phi(n):
            f=factors(n)
            mu=0 if any(i>1 for i in f.values()) else (-1)**len(f)
            phi=n
            for p in f:phi=phi//p*(p-1)
            return mu,phi
        data=[(0,1)]+[mob_phi(i) for i in range(1,z+1)]
        G=sum(F(mu*mu,phi) for mu,phi in data)
        weights=[0]+[d*sum(F(data[j//d][0]*data[j][0],data[j][1])/G for j in range(d,z+1,d)) for d in range(1,z+1)]
        assert weights[1]==1 and sum(map(abs,weights))<4*z/G
        assert sum(weights[d]*weights[h]/lcm(d,h) for d in range(1,z+1) for h in range(1,z+1))==1/G
    print('1200 packing injections and 63 exact Selberg quadratic forms.')


def tail_and_joint_tests():
    for _ in range(1200):
        vals=[rng.randrange(-5,7) for _ in range(10)]
        edges=[rng.choices(vals,k=2) for __ in range(15)]
        med=sorted(x for edge in edges for x in edge)[len(edges)]
        loss=sum(max(x,y,med)-min(x,y,med) for x,y in edges)
        assert loss==min(sum(max(x,y,k)-min(x,y,k) for x,y in edges) for k in vals)
        tail=0
        for k in range(min(vals)+1,max(vals)+1):
            both=sum(x>=k and y>=k for x,y in edges)
            other=sum(x<k and y<k for x,y in edges)
            tail+=len(edges)-max(both,other)
        assert loss==tail
    for _ in range(500):
        groups=[(F(rng.randrange(5,20),100),F(rng.randrange(1,4),100)) for __ in range(3)]
        eps=F(1,100);s=F(5,6);switch=[F(1)]+[b/a for a,b in groups]
        def sixth(x):
            return (1-eps-sum(min(a,b/x) for a,b in groups))**6/x**5
        val=min(map(sixth,switch))
        assert all(sixth(F(k,80))>=val for k in range(1,81))
    print('1200 exact joint-median identities and 500 adversarial density switch tests.')


def operator_tests():
    for _ in range(300):
        P=rng.randint(2,7)
        heights=[1]+list(range(P+1,19))
        points=[(x,1) for x in heights]+[(1,x) for x in heights]
        points += [(x,y) for x in heights[1:] for y in heights[1:] if gcd(x,y)==1]
        left=rng.choices(points,k=12)+[(1,1)]*2
        right=rng.choices(points,k=12)+[(1,1)]*2
        U,V=rng.randint(3,60),rng.randint(3,60)
        S=rng.randint(4,U*V)
        rows=[set() for _ in left];cols=[set() for _ in right];edges=[]
        pairs=list(product(range(len(left)),range(len(right))))
        rng.shuffle(pairs)
        for i,j in pairs:
            c,d=left[i];f,g=right[j]
            if c*g>U or d*f>V or c*d*f*g>S:continue
            if (f,g) in rows[i] or (c,d) in cols[j]:continue
            rows[i].add((f,g));cols[j].add((c,d));edges.append((i,j))
        if not edges:continue
        axis=eta=F(1,10000)
        for neighbors in rows+cols:
            for t in heights[1:]:
                axis=max(axis,F(sum(1<x<=t and y==1 for x,y in neighbors),t),
                         F(sum(1<y<=t and x==1 for x,y in neighbors),t))
            inside=[(x,y) for x,y in neighbors if min(x,y)>1]
            for x in {p for p,q in inside}:
                for y in {q for p,q in inside}:
                    eta=max(eta,F(sum(p<=x and q<=y for p,q in inside),x*y))
        ratio=F(U*V,S);K=cert.box_kernel(ratio)
        bound=cert.schur(ratio,P,axis,eta)
        all_bound=1+4*axis+eta*K
        for trial in range(3):
            X=[1 if trial==0 else rng.randint(0,6) for _ in left]
            Y=[1 if trial==0 else rng.randint(0,6) for _ in right]
            factor=S*sum(x*x for x in X)*sum(y*y for y in Y)
            total=sum(X[i]*Y[j] for i,j in edges)
            nonunit=sum(X[i]*Y[j] for i,j in edges if left[i]!=(1,1) and right[j]!=(1,1))
            assert total**2<=factor*all_bound**2 and nonunit**2<=factor*bound**2
    for p in (1277,65537,1048583):
        c=cert.atom_coefficient(p,F(7,10),F(1,11))
        for k in range(2,60):
            t=F(1,p*k);sq=t*t/2
            mu={(0,0):1-2*t,(1,0):t-sq/2,(0,1):t-sq/2,(1,1):sq}
            mass=[1-t,t]
            for (i,j),val in mu.items():
                assert val**40*p**(11*abs(i-j))<=(mass[i]*mass[j])**28
            for A,B in product(((0,),(1,),(0,1)),repeat=2):
                v=sum(mu[i,j] for i,j in product(A,B))
                assert v**10<=(sum(mass[i] for i in A)*sum(mass[j] for j in B))**7
            assert t**12*p**11<c**12 and 0<sq<=t**2
    print('300 actual local Schur graphs and 174 nonzero large-prime square models.')


if __name__=='__main__':
    circle_tests()
    geometry_tests()
    graph_tests()
    star_tests()
    arithmetic_tests()
    tail_and_joint_tests()
    operator_tests()
    print('PASS')
