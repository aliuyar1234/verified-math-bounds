#!/usr/bin/env python3
"""Rational bounds and graph enumeration for the weighted drawing obstruction."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, lcm

LIM=Q(13,10)
FIRST=(Q(1931,10000),Q(893,1000),Q(22,5))
SECOND=(Q(1979,10000),Q(92555,100000),Q(108,25))


def check(v,why):
    if not v:
        raise ArithmeticError(why)


def positive(p,lo,hi):
    """Prove p >= 0 by integer Bernstein coefficients with bisection."""
    n=len(p)-1
    # Power basis at lo + (hi-lo) u, u in [0,1].
    q=[Q(0)]
    for v in reversed(p):
        q=[v+lo*q[0]]+[lo*q[i]+(hi-lo)*q[i-1] for i in range(1,len(q))]+[(hi-lo)*q[-1]]
    check(q.pop()==0,'polynomial degree')
    # c_i = sum_k<=i q_k C(i,k) / C(n,k).
    b=[v/comb(n,k) for k,v in enumerate(q)]
    den=lcm(*(x.denominator for x in b))
    z=[int(x*den) for x in b]
    B=[sum(comb(i,k)*z[k] for k in range(i+1)) for i in range(n+1)]
    def cert(v,level=0):
        if min(v)>=0:
            return 1
        check(v[0]>=0 and v[-1]>=0 and level<18,'sine minorant')
        a=[];b=[]
        for k in range(n,-1,-1):
            a.append(v[0]<<k)
            b.append(v[-1]<<k)
            v=[x+y for x,y in zip(v,v[1:])]
        return cert(a,level+1)+cert(b[::-1],level+1)
    return cert(B)


def test(abc,lo,hi,charges=(),factor=1):
    """factor D(r) >= a + b sinc(t r) + sum_j charges[j] r^j on [lo,hi]."""
    a,b,t=abc
    check(0<=lo<hi<=3 and (hi<=1 or lo>=1) and t>0 and b>=0,'piece')
    n=72
    p=[Q(0)]*(n+1)
    p[0]=factor*(Q(7,12) if hi<=1 else -Q(3,4))
    p[1]=-p[0]-a
    for j,c in enumerate(charges):
        p[j+1]-=c
    for k in range(1,n,2):
        p[k]-=(-1)**(k//2)*b*t**(k-1)/factorial(k)
    p[0]-=b/t*(t*hi)**(n+1)/factorial(n+1)
    return positive(p,lo,hi)


def total(v,abc):
    a,b,_=abc
    return (v*(v-1)*a-v*b)/2


def check_bounds():
    c,h=Q(78,1000),Q(91,1000)
    d,g=Q(47,1000),Q(95,1000)
    u=Q(23,100)
    calls=0
    calls+=test(FIRST,0,1,[c,0,-2*c,0,c])
    calls+=test(FIRST,1,LIM,[-h,0,h])
    calls+=test(FIRST,LIM,3)
    calls+=test(FIRST,LIM,3,[u],factor=2)
    calls+=test(SECOND,0,1)
    calls+=test(SECOND,1,LIM,[-g,0,g])
    calls+=test(SECOND,LIM,3)
    calls+=test(SECOND,LIM,3,[d+2*g,0,-g])
    for a,b,t in (FIRST,SECOND):
        check(Q(1,2)-a-b/(3*t)>u,'unbounded r')
    check(d-7*g<=0,'long edge tail')
    pay=1-total(7,FIRST)
    check(1+pay<5*u,'fewer than five long edges')
    check(0<pay<h and Q(5,3)*h<2*c,'short set optimization')
    # Minimize c x^2 + 5h(1-x)/3 over the full real line.
    check(pay<Q(5,3)*h-(5*h/3)**2/(4*c),'short five-set')
    check(1-total(7,SECOND)<2*d,'induced matching')
    for n in range(10,14):
        for i in range(n-9):
            m=n-2*i
            check(m>=7 and (1 if m==7 else total(m,FIRST))>=n-9-i,'greedy charges')
    check(2*Q(5,9)**2<1,'six-point octahedron cost')
    for i in range(3):
        check(total(14-2*i,FIRST)>=6-i,'baseline and three final edges')
    # Barycentric coordinates for the exceptional triangle in Section 3.
    corners=((0,0,1),(0,Q(1,2),Q(1,2)),(Q(1,2),)*3,(Q(1,3),)*3)
    for i,(c,x,y) in enumerate(corners):
        lam=(y-x,2*(x-c),2*(c+x+y-1),3*(1-x-y))
        check(lam==tuple(int(j==i) for j in range(4)), 'exceptional triangle')
        check(0<=c<=x<=y and x+y<=1<=x+y+c, 'corner feasibility')
    check(Q(2,3)*Q(3,2)==1 and 2*Q(1,2)==1,'energy weights')
    return calls


def graphs():
    V=range(7)
    edges=list(combinations(V,2))
    five=[set(combinations(S,2)) for S in combinations(V,5)]
    count=0
    for k in range(5):
        for selected in combinations(edges,k):
            count+=1
            X=set(selected)
            if any(not (X&Y) for Y in five):
                continue
            check(any(len(set(e+f))==4 and len(X&set(combinations(sorted(e+f),2)))==2
                      for e,f in combinations(selected,2)),'induced matching or independent five')
    return count


if __name__=='__main__':
    import sys
    from pathlib import Path
    sys.dont_write_bytecode=True
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from weight8_check import verify
    verify()
    print('Weighted drawing obstruction through 14 vertices:',check_bounds(),
          'polynomial intervals,',graphs(),'long-edge graphs.')

