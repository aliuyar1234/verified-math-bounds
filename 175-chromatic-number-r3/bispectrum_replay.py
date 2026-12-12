#!/usr/bin/env python3
"""Second spherical triple check. No imports from the project or third parties."""
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import factorial, isqrt, lcm, comb
from pathlib import Path
import json
import sys

BASE = Path(__file__).resolve().parent
UNIT = 1 << 112


def ensure(ok, text):
    if not ok:
        raise ArithmeticError(text)


def integers(x):
    return type(x) is int or (type(x) is list and all(integers(y) for y in x))


def positive(a, size):
    ensure(len(a) == size and all(len(row) == size for row in a), "dimensions")
    R = [[F(x) for x in row] for row in a]
    for i in reversed(range(size)):
        ensure(R[i][i] > 0, "Schur pivot")
        for j in range(i):
            ensure(R[i][j] == R[j][i], "real symmetry")
            q = R[j][i] / R[i][i]
            for k in range(i):
                R[j][k] -= q * R[i][k]


def poly(l, m):
    # Nonzero coefficients (power, coefficient) of 2^l P_l^(m).
    for j in range((l - m)//2 + 1):
        a = l - 2*j
        u = (-1)**j * comb(l,j) * comb(2*l-2*j,l)
        yield a-m, u * factorial(a)//factorial(a-m)


@lru_cache(maxsize=None)
def evaluations(l,m,top):
    entries = list(poly(l,m))
    return [sum(c*x**b for b,c in entries) for x in range(2, 2*top+3)]


def columns(l, k, top):
    # Generate candidate angular weights by a three-term recurrence.
    # Check every identity on enough distinct arguments to determine
    # a polynomial of degree l+k. No recurrence assumption is trusted.
    A,C = l*(l+1),k*(k+1)
    x = range(2, 2*top+3)
    basis = [[(1-u*u)**m*v*w*(1 if m==0 else 2) for u,v,w in
              zip(x,evaluations(l,m,top),evaluations(k,m,top))] for m in range(k+1)]
    for s in range(l-k,l+k+1,2):
        a = [F(1)]
        for m in range(k):
            diff = (A+C-s*(s+1)-2*m*m)*a[m]
            if m:
                diff -= a[m-1]
            h = m*(m+1)
            a.append(diff / ((A-h)*(C-h)*(1 if m else 2)))
        scale = lcm(*(w.denominator for w in a))
        b = [v.numerator*(scale//v.denominator) for v in a]
        for j,target in enumerate(evaluations(s,0,top)):
            got = sum(coef*row[j] for coef,row in zip(b,basis))
            ensure(got == scale*(target << (l+k-s)), "Legendre identity at integer point")
        yield s,a


def extension_product(A,B):
    # Polynomial arithmetic with s^2=-2.
    a,b=zip(*A)
    c,d=zip(*B)
    re,im=[0]*(len(A)+len(B)-1),[0]*(len(A)+len(B)-1)
    for i,(u,v) in enumerate(zip(a,b)):
        for j,(x,y) in enumerate(zip(c,d)):
            re[i+j]+=u*x-2*v*y
            im[i+j]+=u*y+v*x
    return list(zip(re,im))


def expansion(a,l):
    z=[[(1,0)]]
    for _ in range(l):
        z.append(extension_product(z[-1],a))
    return z


@lru_cache(maxsize=None)
def change(l,reverse):
    # Null vector x=2(t^2-1), b=-s(t^2+1), z=4t.
    if reverse:
        plus=[(1,0),(2,2),(-1,2)]
        minus=[(1,2),(2,-2),(-1,0)]
        north=[(1,-1),(2,0),(-1,-1)]
    else:
        plus=[(1,0),(-2,2),(-1,-2)]
        minus=[(1,-2),(-2,-2),(-1,0)]
        north=[(-1,-1),(2,0),(1,-1)]
    U,V,W=[expansion(a,l) for a in (plus,minus,north)]
    H=[[F(0)]*(2*l+1) for _ in range(2*l+1)]
    def emit(target,source,order,rows):
        p,q=rows[l+target]
        r,t=rows[l-target]
        ensure((p,q)==((-1)**target*r,-(-1)**target*t),'real harmonic')
        scale=F(factorial(l-target),4**l*factorial(l-order))
        H[target][source]=p*scale
        if target:
            H[l+target][source]=-2*q*scale
    for m in range(l+1):
        a,b=extension_product(U[m],W[l-m]),extension_product(V[m],W[l-m])
        real=[(v+x,w+y) for (v,w),(x,y) in zip(a,b)] if m else a
        for j in range(l+1):
            emit(j,m,m,real)
        if m:
            ensure(all(not (v-x)%2 for (v,w),(x,y) in zip(a,b)),'imaginary parity')
            imag=[(w-y,(x-v)//2) for (v,w),(x,y) in zip(a,b)]
            for j in range(l+1):
                emit(j,l+m,m,imag)
    k=lcm(*(x.denominator for r in H for x in r))
    return [[int(x*k) for x in r] for r in zip(*H)],k


def orbit(o,top,cost):
    penalty=defaultdict(F)
    if "triangular" not in o:
        return penalty
    scale,test=o["triangular"]
    ensure(scale>0 and test and all(len(r)==(top+1)**2 for r in test),"field width")
    # Accumulate as one integer scalar product per pair of angular slots.
    den=scale**2
    table={}
    for l in range(top+1):
        X=[a[l*l:(l+1)**2] for a in test]
        blocks=[(list(zip(*X)),1)]
        for reverse in [True,False]:
            mat,q=change(l,reverse)
            block=[[sum(a*b for a,b in zip(row,g)) for row in X] for g in mat]
            blocks.append((block,q))
        Q=lcm(*(g for r,g in blocks))
        for m in range(l+1):
            t=[m,l+m] if m else [0]
            key=l,m
            # Duplicate each feature contributing with weight 1.
            counts=[1,2] if m else [2]
            table[key]=Q,[w*(Q//q) for Z,q in blocks for pos,wgt in zip(t,counts)
                          for _ in range(wgt) for w in Z[pos]]
            squares=sum(wgt*sum(a[pos]**2 for a in X) for wgt,pos in zip(counts,t))
            cost[l]+=F(o["den"]*squares*factorial(l-m),2*den*factorial(l+m))
            for k in range(m,l+1):
                B,v=table[k,m]
                u=table[key][1]
                ensure(len(u)==len(v),"features")
                penalty[l,k,m]=F(o["den"]*sum(a*b for a,b in zip(u,v)),2*den*Q*B)
    return penalty



def smoothing(c,L):
    ensure(c and len(c)*2-2<=L and any(c),"real nonzero smoothing square")
    n=len(c)-1
    b=[F(0)]*(2*n+1)
    for i,a in enumerate(c):
        for j,d in poly(i,0):
            b[j]+=F(d*a,1<<i)
    c2=[F(0)]*(2*n+1)
    for i,u in enumerate(b[:n+1]):
        for j,v in enumerate(b[:n+1]):
            c2[i+j]+=u*v
    out=[]
    for l in range(L+1):
        # Equality to the moments of the square is checked by exact integration.
        q=sum(F(a,1<<l)*v/(j+k+1) for k,a in poly(l,0)
              for j,v in enumerate(c2) if not (k+j)%2)
        out.append(q)
    ensure(out[0]>0,"normalization")
    return [z/out[0] for z in out]


def assoc_jets(L,t):
    # P_l^(m)(t) via the differentiated three-term recurrence.
    row=[[F(1)]]
    for l in range(1,L+1):
        A=row[-1]+[F(0)]
        B=row[-2]+[F(0)]*2 if l>1 else [F(0)]*2
        row.append([((2*l-1)*(t*A[m]+m*A[m-1])-(l-1)*B[m])/l
                    for m in range(l+1)])
    return row


def diffuse(o,L,cost,penalty):
    if 'localized' not in o:
        return
    c,m,rows=o['localized']
    ensure(m>=1 and rows,"smoothing scale")
    w=smoothing(c,L)
    for coeff,tag,p,q,r in rows:
        ensure(tag in [1,2] and coeff>0,"localization sign")
        X,Y,Z=F(p,m),F(q,m),F(r,m)
        A=Z-X*Y
        B=(1-X*X)*(1-Y*Y)-A*A
        ensure(all(-1<=t<=1 for t in (X,Y,Z)) and B>=0,"spherical Gram minors")
        # M^j directly by binomial expansion with imaginary part sqrt(B).
        angles=[sum(comb(j,2*h)*(-B)**h*A**(j-2*h) for h in range(j//2+1))
                for j in range(L+1)]
        x,y=assoc_jets(L,X),assoc_jets(L,Y)
        if tag==2:
            for l,row in enumerate(assoc_jets(L,Z)):
                cost[l]+=coeff*w[l]*w[l]*row[0]
        for l in range(L+1):
            for k in range(l+1):
                a=(coeff if tag==2 else -coeff)*w[l]*w[k]
                for j in range(k+1):
                    u=x[l][j]*y[k][j]+y[l][j]*x[k][j]
                    penalty[l,k,j]+=a*angles[j]*u/(1 if j else 2)



def assemble(o,d):
    B,V = o["B"], o["V"]
    top = len(V)-1
    ensure(1<=top<=64 and len(B)==len(V), "harmonic order")
    cost = defaultdict(F)
    penalty = orbit(o,top,cost)
    diffuse(o,top,cost,penalty)
    tri = defaultdict(F)
    n = {}
    h = {}
    for l in range(top+1):
        for m in range(l+1):
            n[l,m] = factorial(l+m)//factorial(l-m)
            h[l,m] = isqrt(n[l,m])
    for m in range(top+1):
        positive(B[m],top+1-m)
        positive(V[m],top+2-m)
    for l in range(top+1):
        for k in range(l+1):
            for s,coef in columns(l,k,top):
                u=F(0)
                for m,w in enumerate(coef):
                    t=B[m][l-m][k-m]-V[m][l-m][k-m]
                    u += w*(t*h[l,m]*h[k,m]-penalty[l,k,m])
                tri[tuple(sorted([l,k,s]))] += u * (1 if l==k else 2)
        for m in range(l+1):
            q=V[m][l-m]
            v=sum(F(c,1<<(a+l)) for a,c in poly(l,m))
            r=h[l,m]
            cost[l] += (q[l-m]*r*r+2*q[-1]*v*r)/n[l,m]
    for (a,b,c),u in tri.items():
        if not a:
            ensure(b==c, "triangle selection")
            cost[c] += d*u
        else:
            c0=abs(u)*d*F(2*c+1,2)
            cost[a] += c0
            cost[b] += c0
    return cost,[v[-1][-1] for v in V]


def constraints(o,d):
    K=d*o["den"]
    terms=defaultdict(int)
    terms[F(1,2)]=o["lambda"]
    masks=0
    for mult,constant,vec,pair,pts in o["cuts"]:
        n=len(pts)
        ensure(mult>=0 and 1<=n<=18 and n==len(vec) and len(pair)==n*(n-1)//2, "cut")
        ensure(all(len(u)==4 and u[-1]>0 for u in pts),"coordinates")
        P=[[F(b,q[-1]) for b in q[:3]] for q in pts]
        ensure(all(sum(x*x for x in u)==1 for u in P),"unit vectors")
        edges=[(i,j) for i in range(n) for j in range(i)]
        for bits in product(range(2),repeat=n):
            y=constant+sum(q*r for q,r in zip(bits,vec))
            y+=sum(w*bits[i]*bits[j] for w,(i,j) in zip(pair,edges))
            ensure(y>=0, "enumeration")
            masks+=1
        K-=mult*(constant/d+sum(vec))
        for w,(i,j) in zip(pair,edges):
            terms[sum(x*y for x,y in zip(P[i],P[j]))]-=mult*w
    return K+terms.pop(F(1),0),terms,masks


def standard(c,terms):
    N=len(c)-1
    fee=0
    leftover=0
    for x,w in terms.items():
        if not w:
            continue
        if x==-1:
            for i in range(len(c)):
                c[i]+=UNIT*(w if not i%2 else -w)
            leftover+=abs(w)*UNIT
            continue
        ensure(-1<x<1, "interior argument")
        a=x.numerator
        b=x.denominator
        last,now=0,UNIT
        # The impulse response to a perturbation of P_j is at most
        # (l-j+1) in absolute value at P_l.
        fee+=abs(w)
        for l in range(N+1):
            c[l]+=now*w
            u=(2*l+1)*a*now-l*b*last
            v=(l+1)*b
            last,now=now,(2*u+v)//(2*v)
        z=F((N+1)*(N+2),2)
        # Exact rational upper bound on the Euclidean energy at the last pair.
        r=(F(abs(last))+z)**2+((abs(now-F(a,b)*last)+2*z)**2)/(1-x*x)
        leftover+=abs(w)*(1+isqrt(r.numerator//r.denominator))
    for l in range(N+1):
        c[l]-=l*(l+1)//2*fee
    return leftover


def associated(c,stars):
    # Compute 4^l P_l(1/2) exactly. Recover all derivative orders by
    # differentiating the Legendre differential equation.
    top=len(stars)-1
    N=len(c)-1
    ensure(N>=2*top+2,"large-degree threshold")
    z=UNIT << (8*top+16)
    a,b=0,1
    tail=0
    for l in range(N+1):
        k=2*l
        # z times P_l and P_{l-1}, truncated with error <1.
        u=(z*b)>>k
        v=(z*a)>>max(0,k-2)
        f=1
        y0,y1=u,2*l*(2*v-u)
        e0,e1=1,6*l
        den=z*z
        row=0
        for m,w in enumerate(stars[:l+1]):
            # y_m represents z*3^m P_l^(m)(1/2).
            upper=(UNIT*(abs(y0)+e0)**2 + den*f-1)//(den*f)
            row+=upper*w
            t=12*(l+m+1)*(l-m)
            y0,y1=y1,4*(m+1)*y1-t*y0
            e0,e1=e1,4*(m+1)*e1+t*e0
            f*=(l+m+1)*(l-m)
            den*=9
        c[l]-=row
        if l>=N-1:
            tail+=8*(2*l+1)*row
        q,rem=divmod(2*(2*l+1)*b-16*l*a,l+1)
        ensure(not rem,"integer Legendre recursion")
        a,b=b,q
    return F(tail,2*N+3)


def run(path=BASE/"sphere_triples.json",d=F(2463,10000)):
    o=json.loads(Path(path).read_text())
    ensure(set(o)-{"triangular","localized"}=={"den","lambda","end","B","V","cuts"} and all(integers(a) for a in o.values()),"integer input")
    N=o["end"]
    ensure(o["den"]>0 and 0<d<1 and 2<N<=200000,"scale")
    bill,stars=assemble(o,d)
    base,terms,masks=constraints(o,d)
    c=[(base*UNIT)//1]*(N+1)
    hi=standard(c,terms)+associated(c,stars)
    for l,v in bill.items():
        c[l]+=(-v*UNIT)//1
    c[0]-=o["den"]*UNIT
    ensure(min(c)>0,("deficit at",c.index(min(c)),F(min(c),o["den"]*UNIT)))
    ensure(base*UNIT>hi,("tail",hi-base*UNIT))
    print("Independent sphere check passed for",d,"using",masks,"Boolean assignments,",
          len(stars),"orders and",N+1,"explicit degrees.",flush=True)
    return F(min(c),o["den"]*UNIT),F(base*UNIT-hi,o["den"]*UNIT)


if __name__=="__main__":
    if len(sys.argv)==3:
        run(sys.argv[1],F(sys.argv[2]))
    else:
        run()

