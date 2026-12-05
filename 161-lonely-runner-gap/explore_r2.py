#!/usr/bin/env python3
"""Floating exploration only. The exact proof never imports this program.

Scan q, cardinality penalty and prime cutoff jointly. The indicator integration,
one-prime scalar maxima, grouping of primes, and packing optimization here are
numerical approximations. The program also estimates the actual kernel norm
with multiple positive trial vectors. NumPy and SciPy are used only here.
"""
import math
import numpy as np
from scipy.signal import lfilter
from scipy.optimize import brentq
from verify_r2 import primes

def norm_witness(q, r, p):
    l=p**(-1/q)
    ids=np.arange(-120,121)
    best=0
    for shift in (0.,.5):
        a=np.exp(-.4*np.abs(ids-shift))
        a/=a.sum()
        def con(x):
            return lfilter([1],[1,-l],x)+lfilter([1],[1,-l],x[::-1])[::-1]-x
        for _ in range(1200):
            x=con(a**r)
            a1=(x/x.max())**(1/(1-r));a1/=a1.sum()
            if np.max(abs(a-a1))<2e-13:break
            a=a1
        b=a**r;best=max(best,b@con(b))
    return best

ALL=primes(2**19)
# Fine prime sampling through 8192, logarithmic blocks thereafter.
cuts=np.unique(np.r_[ALL[:42],np.geomspace(191,2**19,125).astype(int),
                     [2**k for k in range(10,20)]])
cuts=cuts[cuts>=2]
arr=np.array(ALL);ends=np.searchsorted(arr,cuts,'right')
mult=np.diff(np.r_[0,ends]);sel=mult>0
mid=arr[(ends+np.r_[0,ends[:-1]]-1)//2][sel]
mult=mult[sel];cuts=cuts[sel]
agrid=np.linspace(.00001,.99999,121)

def kernel(l,r):
    l=np.asarray(l);w=1/(1-r)
    young=((1+l**(w/2))/(1-l**(w/2)))**(2/w)
    h=(2*l**w/(1-l**w))**(1/w)
    a0=((1-l)/(1+l))**(1/(2*r-1))
    # Search the atom-peeling quotient on the allowed interval.
    a=a0[:,None]+(1-a0[:,None])*agrid[None,:]
    upper=np.max((a**(2*r)+2*h[:,None]*(a*(1-a))**r)/(1-(1-a)**(2*r)),axis=1)
    return np.minimum(young,np.maximum(1,upper))

def probe(q,sg):
    r=1-(1+sg)/q;a=2*r-1
    if a<=0 or 2*r<=1+sg:return None
    p=mid.astype(float);lp=np.log(p);l=np.exp(-lp/q);w=1/(1-r)
    k=(2*l**(w/2)/(1-l**(w/2)))**(2/w)
    h=(2*l**w/(1-l**w))**(1/w)
    m=kernel(l,r)
    t=1-np.maximum(0,1-k)**(1/a)
    left=np.zeros_like(l);right=np.ones_like(l)*(1-1e-14)
    for _ in range(45):
        u=(left+right)/2
        ok=u**a+k*(1-u)**a>=1
        right=np.where(ok,u,right);left=np.where(ok,left,u)
    t=np.minimum(t,1-left)
    for _ in range(420):
        lo=t*.979
        # lower bound for [1-(1-t)^(2r)]/t on [lo,t] is at t.
        v=-np.expm1(2*r*np.log1p(-np.minimum(t,1-1e-15)))/np.maximum(t,1e-16)
        ok=(h<1)&(lo**(1-r)*(v-m*t**a)>2*h*(1-lo)**r)
        if not np.any(ok):break
        t=np.where(ok,lo,t)
    delta=np.full(len(p),1e5)
    for wgt in np.arange(1,64)/64:
        den=lp/(2*(1+sg))+np.log(wgt)
        delta=np.minimum(delta,np.where(den>0,np.log((1+wgt)/(1-wgt))/np.maximum(den,1e-100),1e6))
    for k0 in (3,5,8,12,16,24,32,40,48,54,59):
        tilt=l+(1-l)*k0/64
        delta=np.minimum(delta,np.log(kernel(tilt,r))/np.log(tilt/l))
    # Finite geometric tail here is exploratory.
    h1=(2*sum(j**w*l**(w*j) for j in range(1,45)))**(1/w)
    delta=np.minimum(delta,2*h1*t**r+2*l/(1-l)**2*t**(2*r))
    C=np.minimum(1/(1-2**(-a)),np.where((t<.5)&(t**a<r),1/np.maximum(1-t**a/r,1e-50),1e6))
    cost=np.cumsum(mult*(1+C)*delta*np.log2(p)/2)
    mass=mult*m*t**(2*r);tail=np.cumsum(mass[::-1])[::-1]-mass
    power=2*r/(1+sg);x=2**19
    tail+=m[-1]*t[-1]**(2*r)*x/((power-1)*np.log(x))
    return cost,tail

def layer(q,P,gam):
    # Midpoints in uniformly spaced sqrt(t) make the small-t tail visible.
    u=(np.arange(700)+.5)/700;t=u**2;R=32/(7*t)
    k=np.minimum(4*np.sqrt(R),2+4.2*np.log(np.maximum(R,7.4)))
    i=2*(1+np.minimum(1,np.sqrt(R/P)));j=gam*k
    M=np.minimum(4+j,(i+j+np.sqrt((i-j)**2+16*j))/2)*np.sqrt(7/(18*t))
    return brentq(lambda W:np.mean(2*u*np.minimum(1,(M/W)**(2/q)))-(1/6-2/4096),1,1e5)

def score(q,sg,P,A,T):
    if sg==0 or T>.65 or not np.isfinite(A):return math.inf
    best=math.inf
    for gamma in (.004,.007,.012,.02,.04,.08,.16):
        W=layer(q,P,gamma)
        for frac in np.linspace(.30,.87,49):
            B=A/frac;h=1-frac-T-1/4096
            if h<=0:continue
            rho=min(1,(q-2)/((q-1)*frac)) if q>=3 else max(.001,min(1,(q-2)/((q-1)*frac)))
            D=W*rho**(q/2-1)*math.sqrt(1-frac*rho)/h
            if D>=P or gamma/D<=.26/P:continue
            tau=min(1/D-1/P,math.sqrt(gamma/D-.26/P))
            e=1.108/(math.log(2)*tau)
            cutoff=27+math.log2((W/h)**2)/sg
            best=min(best,max(B+e,cutoff))
    return best

if __name__=='__main__':
    for p in (2,3,5,7,11):
        print('kernel trial maximum',p,'%.8f'%norm_witness(49/12,.75,p),flush=True)
    qs=np.unique(np.r_[np.arange(2.0625,6,.25),[2.051,2.5,3,3.5,4,49/12,4.5,5,5.5,5.99]])
    sigmas=(0,1/96,1/64,1/48,1/36,1/24)
    caps=(1024,4096,16384,32768,65536,262144)
    total=0;best=(math.inf,);rows=[]
    for q in qs:
        qb=(math.inf,)
        for sg in sigmas:
            v=probe(q,sg)
            for P in caps:
                total+=1
                if v is None:continue
                idx=np.searchsorted(cuts,P,'right')-1
                A=v[0][idx];T=v[1][idx]
                e=score(q,sg,P,A,T)
                if math.isfinite(e):qb=min(qb,(e,q,sg,P,A,T))
        best=min(best,qb)
        print('q scan',round(q,5),tuple(round(float(x),4) for x in qb),flush=True)
    print(total,'grid points; lowest numerical proxy',best)
