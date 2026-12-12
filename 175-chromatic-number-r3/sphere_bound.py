#!/usr/bin/env python3
"""A spherical single-class spectral certificate with Boolean cuts. Stdlib only."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent


def insist(test,label):
    if not test:
        raise ArithmeticError(label)


def onlyints(x):
    return type(x) is int or (type(x) is list and all(onlyints(y) for y in x))


def read(path,upper):
    obj=json.loads(Path(path).read_text())
    insist(all(map(onlyints,obj.values())), 'integer weights')
    N,D=obj['end'],obj['den']
    insist(D>0 and 1<=N<=200000,'scale')
    weights=Counter({F(1,2):obj['lambda']})
    K=D*upper
    masks=0
    for v,b,r,w,P in obj['cuts']:
        n=len(r)
        insist(0<=v and 0<=b and n==len(P) and 1<=n<=18 and len(w)==n*(n-1)//2,'cut data')
        for u in P:
            insist(len(u)==4 and u[-1]>0 and sum(x*x for x in u[:3])==u[-1]**2,'not on sphere')
        values=[b]
        rows=iter(w)
        for i,p in enumerate(P):
            line=[next(rows) for j in range(i)]
            for j,l in enumerate(line):
                q=P[j]
                t=F(sum(p[a]*q[a] for a in range(3)),p[3]*q[3])
                weights[t]-=v*l
            values+=[x+r[i]+sum(y for j,y in enumerate(line) if s&(1<<j)) for s,x in enumerate(values)]
        insist(len(values)==1<<n and min(values)>=0,'invalid Boolean cut')
        masks+=len(values)
        K-=v*(sum(r)+b/upper)
    K+=weights.pop(F(1),0)
    insist(K>0 and K+sum(weights.values())>=D,'constant mode')
    return N,D,K,{x:w for x,w in weights.items() if w},masks


def verify_sphere_bound(path=HERE/'sphere_upper.json',upper=F(2577,10000)):
    N,D,K,weights,masks=read(path,upper)
    # Work in units of 10^-32. Hold both components of the Legendre energy.
    R=10**32
    vals=[(K*R)//1]*(N+1)
    tail=0
    for x,w in weights.items():
        a,b=x.as_integer_ratio()
        if x==-1:
            for j in range(1,N+1):vals[j]+=(-1)**j*w*R
            tail+=abs(w)*R
            continue
        insist(abs(a)<b,'dot product')
        d=b*b-a*a
        # The local coordinate error is <1. The energy norm of (0,1)
        # is b/sqrt(b^2-a^2). The homogeneous transition is nonexpanding.
        cost=1+isqrt(b*b//d)
        p,q=R,R*a//b
        for j in range(1,N+1):
            vals[j]+=w*q-abs(w)*j*cost
            p,q=q,((2*j+1)*a*q-j*b*p)//((j+1)*b)
        sq=b*(b*(p*p+q*q)-2*a*p*q)
        tail+=abs(w)*min(R,isqrt(sq//d)+1+(N+1)*cost)
    insist(min(vals[1:])>=0,'nonconstant harmonic')
    insist(K*R>tail,'unbounded harmonic tail')
    print(f"Spherical Boolean upper bound {upper}. {masks} masks, {len(weights)} heights, "
          f"degrees through {N} and analytic tail.",flush=True)


if __name__=='__main__':
    import sys
    if len(sys.argv)==3:
        verify_sphere_bound(sys.argv[1],F(sys.argv[2]))
    else:verify_sphere_bound()
