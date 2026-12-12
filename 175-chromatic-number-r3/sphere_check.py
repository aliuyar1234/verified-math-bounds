#!/usr/bin/env python3
"""Exact arithmetic for the unit sphere. No numerical packages."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import zip_longest
from math import comb, factorial, lcm, gcd
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent


def check(ok,what):
    if not ok:
        raise ArithmeticError(what)


def atan_bounds(x,terms=60):
    # Alternating arctangent series, 0 <= x < 1.
    check(0<=x<1 and terms%2==0,"atan range")
    v=sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(terms))
    return v,v+x**(2*terms+1)/(2*terms+1)


def area():
    # theta = 2 atan(1/sqrt(2)) = arccos(1/3).
    q=10**22
    from math import isqrt
    t=isqrt(q*q//2)
    a,b=atan_bounds(F(1,5))
    c,d=atan_bounds(F(1,239))
    p0,p1=16*a-4*d,16*b-4*c
    lo=atan_bounds(F(t,q))[0]
    hi=atan_bounds(F(t+1,q))[1]
    check(0<p0<p1 and F(236780515,10**9)<2-9*hi/p0<2-9*lo/p1<F(236780516,10**9),'area interval')
    # Three caps also beat 1/5: 3/2 - (3/4) sqrt(3) > 1/5.
    check((F(3,2)-F(1,5))**2>3*F(3,4)**2,'three-cap comparison')
    # Bounds for the nonzero-degree cover obstruction in SPHERE_COVERS.md.
    c0=F(816,1000)
    check(c0*c0<F(2,3) and p1<4 and
          (1-c0)/(1+c0)<p0/30-(p1/30)**3/6, 'wedge area')
    for deg,t in [(2,2),(3,3),(4,5),(5,5)]:
        check(2*t-deg<=30*(1-F(deg,2)+F(t,8-deg)) and 2<F(30,8-deg),'incidence bound')
    for s in range(5):
        check(min(4,2*s)<=30*F(s,12),'quadrilateral incidence')
    print("Separated spherical covers: area and all incidence cases passed.",flush=True)
    print("Spherical Reuleaux construction: 0.236780515 < area fraction < 0.236780516.",flush=True)


def plus(a,b,scale=1):
    return [x+scale*y for x,y in zip_longest(a,b,fillvalue=0)]


def times(a,v):
    return [x*v for x in a]


def at(p,v):
    t=0
    for x in reversed(p):
        t=t*v+x
    return t


def diff(p):
    return [k*x for k,x in enumerate(p) if k]


@lru_cache(maxsize=None)
def basis(L,legendre):
    p=[[F(1)],[F(0),F(1)]]
    for k in range(1,L):
        a,b=(F(2*k+1,k+1),F(k,k+1)) if legendre else (2,1)
        p.append(plus([F(0)]+times(p[-1],a),p[-2],-b))
    return p[:L+1]


def expand(weights,legendre):
    result=[]
    for v,p in zip(weights,basis(len(weights)-1,legendre)):
        result=plus(result,p,v)
    return result


def affine(p,a,b):
    # p(a+b x), clearing denominators before Horner composition.
    d=lcm(*(x.denominator for x in p))
    t=lcm(a.denominator,b.denominator)
    u,v=int(t*a),int(t*b)
    f=[0]
    mult=1
    for z in reversed(p):
        f=[u*x+v*y for x,y in zip(f+[0],[0]+f)]
        f[0]+=int(d*z)*mult
        mult*=t
    return [F(z,d*(mult//t)) for z in f[:-1]]


def cheb_coeff(p,M):
    # cos(phi)^k = 2^-k sum_j binom(k,j) cos((k-2j)phi).
    D=lcm(*(v.denominator for v in p)) << (len(p)-1)
    out=[0]*(M+1)
    for k,v in enumerate(p):
        u=(v.numerator*(D//v.denominator))>>k
        for j in range((k+1)//2+0,k+1):
            m=2*j-k
            if m>M:break
            out[m]+=u*comb(k,j)*(2 if m else 1)
    return [F(v,D) for v in out]


def divide(p,r):
    q=[p[-1]]
    for x in reversed(p[1:-1]):
        q.append(x+r*q[-1])
    check(p[0]+r*q[-1]==0,'polynomial root')
    return q[::-1]


def nonnegative(p,label,root=None):
    if not any(p):
        return 0
    if root is not None and -1<root<1:
        p=divide(divide(p,root),root)
    while len(p)>1 and p[-1]==0:
        p.pop()
    d=len(p)-1
    # In the Bernstein basis on [-1,1] with integer common scale.
    den=lcm(*(x.denominator for x in p))
    vals=[0]*(d+1)
    for k,x in enumerate(p):
        z=int(x*den)
        for j in range(k+1):
            vals[j]+=z*comb(k,j)*(-1)**(k-j)*(1<<j)
    co=[sum(vals[j]*comb(i,j)*factorial(j)*factorial(d-j) for j in range(i+1)) for i in range(d+1)]
    def test(b,level):
        if min(b)>=0:return level
        check(b[0]>=0 and b[-1]>=0 and level<26,'negative/unresolved '+str(label))
        left=[];right=[]
        for i in range(d+1):
            left.append(b[0]<<(d-i))
            right.append(b[-1]<<(d-i))
            b=[x+y for x,y in zip(b,b[1:])]
        return max(test(left,level+1),test(right[::-1],level+1))
    return test(co,0)


def posdef(matrix):
    # Error <= one integer per entry. Reserve the full row length.
    scale=10**17
    n=len(matrix)
    check(all(len(x)==n for x in matrix) and all(list(row)==col for row,col in zip(zip(*matrix),matrix)),'symmetric')
    m=[[(v*scale)//1-(n if i==j else 0) for j,v in enumerate(row)] for i,row in enumerate(matrix)]
    last=1
    for j in range(n):
        diag=m[j][j]
        check(diag>0,'nonpositive PSD minor')
        for u in range(j+1,n):
            for v in range(j+1,u+1):
                q,r=divmod(m[u][v]*diag-m[u][j]*m[v][j],last)
                check(r==0,'elimination')
                m[u][v]=q
        last=diag


def latitude(t):
    return (1-3*t*t)/(1+3*t*t),2*t/(1+3*t*t)


def rat(ab):
    check(len(ab)==2 and all(type(x) is int for x in ab) and ab[1]>0,'rational')
    return F(*ab)


def coupled(path):
    data=json.loads(Path(path).read_text())
    k=data['colors']
    check(type(k) is int and k>=3,'colors')
    pars=[rat(ab) for ab in data['t']]
    n=len(pars)-1
    z,s=zip(*(latitude(t) for t in pars))
    check(len(set(z))==n+1 and z[n]==F(1,2) and min(s)>0,'latitudes')
    mu=[rat(x) for x in data['spectrum']]
    check(sum(mu)==1 and min(mu)>=0 and mu[0]==F(1,k),'spectrum')
    f=expand(mu,True)
    check(at(f,F(1,2))==at(diff(f),F(1,2))==0,'unit exclusion')
    F0=[at(f,x) for x in z]
    P=data['Q']
    M=len(P[0])-1
    check(len(P)==n*(n+1)//2 and all(len(row)==M+1 for row in P),'Q shape')
    row=iter(P)
    QR=[[[F(0)]*(n+1) for i in range(n+1)] for m in range(M+1)]
    TR=[[[F(0)]*(n+1) for i in range(n+1)] for m in range(M+1)]
    triples={}
    depth=0
    tests=0
    def prove(p,label,root=None):
        nonlocal depth,tests
        depth=max(depth,nonnegative(p,label,root))
        tests+=1
    prove(f[:],'f',F(1,2))
    prove(plus([1],f,-1),'1-f')
    for i in range(n+1):
        for j in range(i+1):
            a=z[i]*z[j]
            b=3*s[i]*s[j]
            root=(F(1,2)-a)/b
            ff=affine(f,a,b)
            coeff=cheb_coeff(ff,M)
            q=[rat(x) for x in next(row)] if i<n else [F(0)]*(M+1)
            h=expand(q,False)
            for m in range(M+1):
                TR[m][i][j]=TR[m][j][i]=coeff[m]
                QR[m][i][j]=QR[m][j][i]=q[m]
            if i==j:check(at(h,1)==F0[i],'coincident endpoints')
            if -1<=root<=1:check(at(h,root)==0,'unit edge in triangle')
            for d in range(n+1):
                c=(z[d]-a)/b
                if -1<=c<=1:
                    key=tuple(sorted((i,j,d)))
                    v=at(h,c)
                    check(triples.setdefault(key,v)==v,'permutation of a triple')
            prove(h[:],('same',i,j),root)
            prove(plus(ff,h,-1),('endpoints',i,j),root)
            prove(plus([F0[i]],h,-1),('first',i,j))
            prove(plus([F0[j]],h,-1),('second',i,j))
            prove(plus(plus([1-F0[i]-F0[j]],ff,-1),h,2),('distinct',i,j))
    # Conditional mean block and the orthogonal contrasts of the other labels.
    for m in range(M+1):
        cm=[[QR[m][i][j]-(F0[i]*F0[j] if not m else 0) for j in range(n)] for i in range(n)]
        posdef(cm)
        rm=[[(k-1)*TR[m][i][j]-k*QR[m][i][j]+(F0[i]+F0[j]-1 if m==0 else 0)
             for j in range(n+1)] for i in range(n+1)]
        posdef(rm)
    print(f"Feasible {k}-color relaxation: {n}+1 latitudes, spectral degree {len(mu)-1}, "
          f"Q modes 0..{M}, {len(triples)} unordered triples, {tests} continuous polynomials "
          f"(depth {depth}), {2*(M+1)} strict matrix checks.",flush=True)


if __name__=='__main__':
    import sys
    area()
    for filename in sys.argv[1:] or [HERE/'sphere_six.json']:
        coupled(filename)
