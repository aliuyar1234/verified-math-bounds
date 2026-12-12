#!/usr/bin/env python3
"""Second exact verifier for the R^3 witnesses. No project imports, no floats.

Uses scaled integer Legendre polynomials, rational LDL^T, dyadic complex
exponentials with explicit error radii, outward Bessel intervals and centered
Lagrange interpolation in the power basis. See DENSITY_PROOF.md.
"""
import json
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial, isqrt, prod
from pathlib import Path

BASE = Path(__file__).resolve().parent
UNIT = 1000
P_SCALE = 1 << 84
PREC = 56
FIX = 1 << PREC


def demand(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def natural_data(x):
    return type(x) is int or (type(x) is list and all(map(natural_data, x)))


def ldl(mat, n):
    demand(len(mat) == n and all(len(r) == n for r in mat), 'shape')
    L = [[Q(0)] * n for _ in range(n)]
    diag = []
    for i in range(n):
        for j in range(i + 1):
            demand(mat[i][j] == mat[j][i], 'asymmetry')
            v = Q(mat[i][j]) - sum(L[i][k] * L[j][k] * diag[k] for k in range(j))
            if j < i:
                L[i][j] = v / diag[j]
            else:
                demand(v > 0, 'LDL pivot')
                diag.append(v)
                L[i][i] = Q(1)


def bounded_ldl(mat,n):
    """Integer lower enclosures for repeated high-order Schur complements.

    Every matrix stored in the iteration is below the exact Schur complement
    of the preceding one. Any indeterminate pivot rejects the certificate.
    """
    demand(len(mat)==n and all(len(r)==n for r in mat), 'shape')
    demand(mat==[list(row) for row in zip(*mat)], 'asymmetry')
    lower=[[v<<64 for v in row[:i+1]] for i,row in enumerate(mat)]
    while lower:
        pivot=lower[0][0]
        demand(pivot>0,'nonpositive Schur lower bound')
        sub=lower[1:]
        width=len(sub)
        for j,r in enumerate(sub):
            r[j+1]-=width
        first=[r[0] for r in sub]
        lower=[[v-(r[0]*y)//pivot for v,y in zip(r[1:],first)] for r in sub]


@lru_cache(maxsize=4000)
def polys(x, L):
    """Integer recurrence for (2b)^k P_k(a/b). Nearest rounding, radius 1/2."""
    demand(-1 <= x <= 1, 'angle outside [-1,1]')
    a, b = x.as_integer_ratio()
    val, power = [1, 2 * a], [1, 2 * b]
    for k in range(1, L + 116):
        q, rem = divmod((4 * k + 2) * a * val[k] - k * (2 * b)**2 * val[k-1], k+1)
        demand(rem == 0, 'integer Legendre recurrence')
        val.append(q)
        power.append(power[-1] * (2 * b))
    rounded = [(2 * P_SCALE * v + w) // (2*w) for v,w in zip(val[:L+1], power)]
    if abs(a) == b:
        return rounded, P_SCALE
    # Multiply the Sonin envelope by (2b)^(2m) (1-x^2) at m=L+115.
    v, w = val[-2] * (2*b), val[-1]
    sq = (b*b * (v*v + w*w) - 2*a*b*v*w) * P_SCALE**2
    tail = isqrt(sq // ((b*b-a*a) * power[-1]**2)) + 1
    for v, w in zip(val[L+1:], power[L+1:]):
        tail = max(tail, (abs(v) * P_SCALE + w-1)//w)
    return rounded, min(P_SCALE,tail)


@lru_cache(maxsize=256)
def dyadic_legendre(x, N):
    """Bonnet with a generating-function forward error bound, uniform in x."""
    a,b=x.as_integer_ratio()
    demand(-b<=a<=b, 'invalid cosine')
    if abs(a)==b:
        return [P_SCALE if not k%2 else P_SCALE*(a//b) for k in range(N+1)], P_SCALE
    shift=80
    one=P_SCALE << shift
    def closest(x,y):
        return (2*x+y)//(2*y)
    # The recurrence residual at step k is at most (k+1)/2.
    # Integrating the inhomogeneous generating function bounds the accumulated
    # coefficient error by (k+1)^2 units through step k. No denominator growth.
    a0,a1=one,closest(one*a,b)
    out=[P_SCALE]
    after=0
    for k in range(1,N+116):
        if k<=N:
            out.append((a1+(1<<(shift-1)))>>shift)
        else:
            after=max(after,abs(a1))
        a0,a1=a1,closest((2*k+1)*a*a1-k*b*a0,(k+1)*b)
    err=(N+118)**2
    demand(err*2<1<<shift, 'Legendre error budget')
    # Evaluate Sonin's expression as x^2 + (y-dx)^2/(1-d^2).
    sq=(abs(a0)+err)**2+((abs(b*a1-a*a0)+(b+abs(a))*err)**2)//(b*b-a*a)
    bound=max(after+err,isqrt(sq)+1)
    return out, min(P_SCALE,(bound+(1<<shift)-1)>>shift)


def sorted3(a,b,c):
    return tuple(sorted((a,b,c)))


def four_term(code, sides, edges, coeff, weights, residual):
    """Verify feasibility of four points from their Gram principal minors."""
    demand(len(sides)==len(edges)==3 and coeff >= 0 and min(sides+edges)>0,'four lengths')
    r,s,u = sides
    v,w,z = edges
    a,b,c = 2*r*r,2*s*s,2*u*u
    d,e,f = r*r+s*s-v*v,r*r+u*u-w*w,s*s+u*u-z*z
    demand(a*b>=d*d and b*c>=f*f and a*c>=e*e, 'four-point sides')
    demand(a*b*c+2*d*e*f>=a*f*f+b*e*e+c*d*d, 'four-point Gram')
    T = [sorted3(r,s,v),sorted3(r,u,w),sorted3(s,u,z)]
    if code == 1:
        weights[r] -= coeff
        vals = (-1,-1,1)
    elif code==3:
        weights[r]+=coeff
        weights[z]-=coeff
        weights[v]+=coeff
        weights[w]+=coeff
        vals=(1,1,-1)
    else:
        demand(code == 2,'four-point type')
        for length in sides:
            weights[length] += coeff
        vals = (1,1,1)
    for key,sign in zip(T,vals):
        residual[key] += sign * coeff
    return coeff if code in (2,3) else 0



@lru_cache(maxsize=None)
def powers(l):
    """Integer coefficients of 2^l P_l, by Rodrigues."""
    from math import comb
    return tuple((l-2*j,(-1)**j*comb(l,j)*comb(2*l-2*j,l))
                 for j in range(l//2+1))


@lru_cache(maxsize=None)
def triple_integral(l,m,k):
    total=Counter()
    for i,u in powers(l):
        for j,v in powers(m):
            for h,w in powers(k):
                total[i+j+h]+=u*v*w
    return sum((Q(w,h+1) for h,w in total.items() if not h%2),Q(0))/(1<<(l+m+k))


@lru_cache(maxsize=None)
def triple_table(depth):
    from math import lcm
    table=[]
    for i in range(depth):
        for j in range(i+1):
            values=[(2*k+1)*triple_integral(i,j,k) for k in range(i+j+1)]
            demand(sum(values)==1 and min(values)>=0,'triple integral signs')
            terms=[]
            for k,v in enumerate(values):
                if v:
                    demand(not (i+j-k)%2,'parity')
                    terms.append((k,v*(-1)**((i+j-k)//2)))
            table.append((i,j,terms))
    den=lcm(*(q.denominator for _,_,values in table for _,q in values))
    # Use grouped dot products, the degree weights are applied in the node routine.
    return den,[(i,j,[(k,int(den*v)) for k,v in values]) for i,j,values in table]


class More:
    def __init__(self,o,r,L):
        self.pairs=[]
        self.filters={}
        self.extra=Q(0)
        n=len(r)
        for i,m,A in o.get('exchange',[]):
            demand(0<=i<n and m>0 and A and 2*len(A)<=L+2,'reversal parameters')
            demand(all(len(a)==n+3 for a in A) and
                   all(v[-1]==0 for v in A[1:]),'moment vector length')
            self.pairs.append((i,A,m,*triple_table(len(A))))
            self.extra+=Q((sum(A[0])-A[0][-2])**2,m)
        for k,x,y,mat in o.get('wave',[]):
            demand(abs(x)+abs(y)<=99 and 0<=k<=L,'multiplier strictly positive')
            ldl(mat,n+2)
            self.filters.setdefault((x,y),[]).append((k,mat))
            if k==0:self.extra+=Q(100*sum(sum(row[:n+1]) for row in mat[:n+1]),100+x+y)
        self.active=bool(self.filters or self.pairs)
        self.modes=len(self.filters)
        demand(self.modes<=5 and (not self.active or 'deriv' in o),'kernel format')
        self.scale=(100*FIX)**self.modes

    def accumulate(self,H,r,C):
        n=len(r)
        for i,T,m,_,_ in self.pairs:
            C[r[i]]-=m-2*T[0][-1]
        for L,ref in enumerate(H):
            for i,T,_,_,_ in self.pairs:
                if L>=len(T):continue
                for j,v in enumerate(T[L][:n]):
                    term=4*P_SCALE*v
                    ref[j][i]+=term
                    ref[i][j]+=term
        for seq in self.filters.values():
            for k,Z in seq:
                for i in range(n):
                    for j in range(n):
                        H[k][i][j]+=4*P_SCALE*Z[i][j]

    def value(self,v,A,u):
        # The entries of A have a common denominator FIX.
        for i,T,c,m,seq in self.pairs:
            y=[sum(row[k]*a[j] for k,a in enumerate(A))+row[-1]*FIX
               for j,row in enumerate(T)]
            w=m*FIX*sum((2*j+1)*a*a for j,a in enumerate(y))
            z=[a*(2*j+1) for j,a in enumerate(y)]
            for j,h,terms in seq:
                w+=(2 if j!=h else 1)*z[j]*z[h]*sum(
                    f*A[i][k] for k,f in terms)
            v-=w//(2*m*c*FIX)
        divs=[100*FIX+x*u+y*A[-2][0] for x,y in self.filters]
        poly=v*prod(divs)
        for j,seq in enumerate(self.filters.values()):
            q=0
            for k,W in seq:
                line=[s[k] for s in A]
                q+=(2*k+1)*sum(a*sum(b*w for b,w in zip(line,row))
                               for a,row in zip(line,W))
            poly-=q*100*FIX*prod(divs[:j]+divs[j+1:])
        return poly

    def remote(self,r,K,gamma,even,odd,a,b):
        for i,T,c,_,_ in self.pairs:
            heights=[]
            errors=[]
            for l,row in enumerate(T):
                weight=Q(2*l+1,c)
                # The coefficient of the scalar X(x) is nonzero only at l=0.
                if l==0:
                    K-=weight*row[-1]**2/2
                    gamma-=weight*row[-1]*row[-2]
                if not l%2:even+=weight*row[-2]**2/2
                else:odd+=weight*row[-2]**2/2
                heights.append(abs(row[-1])+abs(row[-2]))
                slopes=abs(row[-2])*(1+l*(l+1)//2)
                errors.append(slopes+sum(Q(abs(v)*UNIT,d) for d,v in zip(r,row)))
            # The linearization coefficients of each product sum to one.
            h1=sum((2*j+1)*v for j,v in enumerate(heights))
            a+=Q(UNIT*h1*h1,2*r[i]*c)
            h2=sum((2*j+1)*v*v for j,v in enumerate(heights))
            e2=sum((2*j+1)*v*v for j,v in enumerate(errors))
            if h2:
                rho=1+isqrt(int(e2/h2))
                a+=(rho*h2+e2/rho)/c
            b+=e2/c
        parity={}
        for (x,y),seq in self.filters.items():
            mult=Q(100*UNIT,100*UNIT-abs(x)*UNIT-abs(y))
            z=parity.setdefault(x,[Q(0),Q(0)])
            for j,W in seq:
                w=W[-1][-1]*(2*j+1)
                z[j%2]+=w
                fac=[Q(UNIT,d) for d in r]+[1+j*(j+1)//2]
                err1=2*(2*j+1)*sum(abs(h)*p for p,h in zip(fac,W[-1]))
                err2=(2*j+1)*sum(u*v*abs(t) for u,row in zip(fac,W)
                                  for v,t in zip(fac,row))
                a+=err1*mult+w*mult**2*Q(abs(y),100)
                b+=err2*mult
        # Rational intervals on [-1,1], with a separate loss for each filter.
        def worst(left,right):
            u,v=sorted([left*left,right*right])
            if left<=0<=right:u=0
            value=K+min(gamma*left,gamma*right)-odd-max((even-odd)*u,(even-odd)*v)
            for x,(E,O) in parity.items():
                top=O+max((E-O)*u,(E-O)*v)
                value-=top*100/(100+min(x*left,x*right))
            return value
        N=2048
        phase=min(worst(Q(h,N),Q(h+1,N)) for h in range(-N,N))
        return a,b,phase

    def size(self,K,C,slices,r,deg,gamma):
        data=Counter({0:abs(K)})
        data[UNIT]+=abs(gamma)
        for d,u in C.items():data[d]+=abs(u)
        rr=r+[UNIT]
        for i,j,row in slices:
            for l,w in enumerate(row):
                data[rr[i]+rr[j]]+=abs(w)*(2+l*(l+1)//2)**((i==len(r))+(j==len(r)))
        for i,T,c,_,_ in self.pairs:
            h=[sum(map(abs,row[:-1]))+abs(row[-1])+abs(row[-2])*(1+k*(k+1)//2)
               for k,row in enumerate(T)]
            data[2*max(rr)]+=Q(sum((2*l+1)*v*v for l,v in enumerate(h)),2*c)
            data[2*max(rr)+r[i]]+=Q(sum((2*l+1)*v for l,v in enumerate(h))**2,2*c)
        for seq in self.filters.values():
            for l,M in seq:
                w=[1]*(len(r))+[2+l*(l+1)//2]
                for i,row in enumerate(M):
                    for j,x in enumerate(row):
                        data[rr[i]+rr[j]]+=(2*l+1)*abs(x)*w[i]*w[j]
        size=prod(Q(100+abs(x)+abs(y),100) for x,y in self.filters)
        amount=sum(data.values())*size
        freq=sum(v*(k+UNIT*self.modes)**deg for k,v in data.items())*size
        error=4*FIX*(3+self.modes)*amount+2**self.modes*len(self.pairs)
        return -((-freq)//1),-((-error*self.scale)//1)



def read(path, upper, full=False):
    o = json.loads(Path(path).read_text())
    demand(all(map(natural_data,o.values())),'integer data')
    common=set('radii den lam B V z linear G'.split())
    extra=set(o)-common-{'weights','wave','exchange','background'}
    demand(common<=set(o) and extra in [{'angular'},
           {'linked','upper','lower','cuts'},
           {'linked','upper','lower','cuts','end','tailV'},
           {'linked','upper','lower','cuts','end','tailV','deriv','cosine'}], 'unknown certificate format')
    D = o['den']
    r = list(o['radii'])
    n = len(r)
    V, B = o['V'], o['B']
    G, Z = o['G'], o['z']
    L = len(V)-1
    demand(D>0 and 1<=n<=40 and 0<L<=400 and 0<min(r)<=max(r)<=2000,'dimensions')
    demand(len(G)==len(Z)==n and min(Z)>=0,'tails')
    end=o.get('end',L)
    remainder=o.get('tailV',[])
    tilt=o.get('weights',[1]*n)
    demand(len(tilt)==n and all(v>=1 for v in tilt) and ('weights' not in o or remainder),'angular scaling')
    demand((end==L and remainder==[]) or
           (L<=end<=16384 and len(remainder)==2 and sum(Z)==0),'parity')
    demand(all(not x % 2 for mat in remainder for row in mat for x in row), 'even weights')
    deriv=o.get('deriv', [])
    gamma=o.get('cosine', 0)
    demand('deriv' not in o or len(deriv)==len(V),'extra rows')
    for mat in [B]+V+remainder:
        ldl(mat,n+1)
    for l,row in enumerate(deriv):
        demand(len(row)==n+2,'derivative weight dimension')
        # Put the derivative first, changing all pivots of this LDL test.
        ldl([[row[-1]]+row[:-1]]+[[row[i]]+v for i,v in enumerate(V[l])],n+2)
    K = D*upper-B[-1][-1]-sum(Z)
    demand(K.denominator==1,'common denominator')
    K = int(K)
    C = Counter({UNIT:o['lam']})
    for i in range(n):
        C[r[i]] -= B[i][-1]+B[-1][i]+G[i]
    for code,d,v in o['linear']:
        demand(code in (1,2) and d>0 and v>=0,'two-point cut')
        if code==1:
            C[d]-=v
        else:
            C[d]+=2*v
            C[2*d]-=v
            K-=v

    if 'background' in o:
        threshold,additions=o['background']
        demand(0<threshold and threshold<=10**6*upper and deriv,'constant multiplier threshold')
        start=deriv[0]
        test=[row+[start[i]] for i,row in enumerate(V[0])]+[start]
        mats=[(0,0,test)]
        for deg,u,v,W in o.get('wave',[]):
            if deg==0:mats.append((u,v,W))
        demand(len(additions)==len(mats),'constant moment count')
        for index,(a,b,base) in enumerate(mats):
            w=additions[index]
            demand(len(w)==n+3 and 100+a+b>0,'constant moment size')
            extended=[[w[-1]]+w[:-1]]+[[v]+row for v,row in zip(w,base)]
            ldl(extended,n+3)
            denom=(100+a+b)*threshold
            K+=w[-1]-(100*(10**6*w[-1]+2*threshold*sum(w[:-2]))+denom-1)//denom
            C.update({d:sum(2*t for k,t in zip(r,w) if k==d) for d in set(r)})
    # Compile both file formats into triangle coefficients. For old witnesses
    # expand upper and lower inequalities separately, even at repeated indices.
    pending = Counter()
    arcs = []
    for i,j,d,p,m in o.get('angular',[]):
        demand(min(p,m)>=0 and 0<=j<=i<n and d>0, 'legacy angular term')
        arcs.extend(((i,j,d,p),(i,j,d,-m)))
        C[d]-=p
    for i,j,d,w in o.get('linked',[]):
        demand(0<=j<=i<n and d>0,'triangle reference')
        pending[sorted3(r[i],r[j],d)] += w
        arcs.append((i,j,d,w))
    for code,a,b,v in o.get('cuts',[]):
        K-=four_term(code,a,b,v,C,pending)
    for a,b,c,x,y,v in o.get('lower',[]):
        demand(0<a<=b<=c<=a+b and v>=0 and not (Counter([x,y])-Counter([a,b,c])),'two incident sides')
        pending[a,b,c]+=v
        K-=v
        C[x]+=v
        C[y]+=v
    for a,b,c,d,v in o.get('upper',[]):
        demand(0<a<=b<=c<=a+b and d in (a,b,c) and v>=0,'drop a vertex')
        pending[a,b,c]-=v
        C[d]-=v
    demand(all(x<=0 for x in pending.values()),'positive triple term')

    # Common unit 1/(4 D P_SCALE); for i==j the entire entry is on the
    # diagonal. For i>j each off-diagonal receives half the entry.
    # The reserve is for 1/2 unit in the exact case, 1 unit for large degrees.
    def multiplier(l):
        if l<=L:return V[l]
        if l<=end:return remainder[l%2]
        return remainder[l-(end+1)]
    H = [[[4*P_SCALE*(multiplier(l)[i][j]+(G[i] if i==j else 0)-(B[i][j] if not l else 0))
           for j in range(n)] for i in range(n)] for l in range(end+1+len(remainder))]
    other=More(o,r,L)
    other.accumulate(H,r,C)
    reserves = [0]*n
    costs = [0]*n
    for i,j,d,w in arcs:
        if not w:
            continue
        x=Q(r[i]**2+r[j]**2-d**2, 2*r[i]*r[j])
        vv,tail=dyadic_legendre(x,end) if end>500 else polys(x,end)
        if remainder and abs(x)==1:
            tail=0
            H[-2][i][j]+=2*P_SCALE*w
            H[-2][j][i]+=2*P_SCALE*w
            H[-1][i][j]+=2*P_SCALE*w*int(x)
            H[-1][j][i]+=2*P_SCALE*w*int(x)
        if i==j:
            costs[i] += 2*abs(w)*tail
            reserves[i] += 2*abs(w)
            for h,y in zip(H,vv):
                h[i][i] += 4*w*y
        else:
            fee=abs(w)*tail
            costs[i] += -(-fee*tilt[j]//tilt[i])
            costs[j] += -(-fee*tilt[i]//tilt[j])
            reserves[i] += abs(w)
            reserves[j] += abs(w)
            for h,y in zip(H,vv):
                h[i][j] += 2*w*y
                h[j][i] += 2*w*y
    for i in range(n):
        if remainder:
            for h in H[-2:]:
                h[i][i]-=2*costs[i]
        else:
            demand(costs[i]<=2*P_SCALE*(G[i]+Z[i]),'Legendre remainder')
        for h in H[:end+1]:
            h[i][i]-=reserves[i]*(2 if end>500 else 1)
    for l,h in enumerate(H):
        if l<=L or l>end or l%157==0:
            ldl(h,n)
        else:
            bounded_ldl(h,n)
    for v in V:
        for i in range(n):
            v[i][i]-=Z[i]
    if remainder:
        for parity,X in enumerate(remainder):
            for i,j in product(range(n+1),repeat=2):
                v=X[i][j]
                u=(r+[UNIT])[i]
                y=(r+[UNIT])[j]
                C[abs(u-y)]-=v//2
                C[u+y]-=(-1)**parity*(v//2)
                for A in V[parity::2]:
                    A[i][j]-=v
        K+=C.pop(0,0)
    C={d:w for d,w in C.items() if w}
    demand(K>0 and min(C)>0,'limit and lengths')
    excess=K+gamma+sum(C.values())-sum(sum(v) for v in V[0])-D
    excess=(excess-other.extra)//1
    demand(excess>=0,'atom at zero')
    print(Path(path).name, 'independent LDL and triangle accounting passed, origin surplus',
          excess, 'limit', K, 'scale', D, flush=True)
    ans=K,C,r+[UNIT],V,D,deriv,gamma
    return ans+(other,) if full else ans


@lru_cache(maxsize=None)
def terms(bits):
    k, fac = 0, 1
    while fac <= (1 << bits):
        k += 1
        fac *= 2*k
    return k


@lru_cache(maxsize=160000)
def exponential(n, divisor, bits):
    """Enclose 2^bits exp(i n/divisor) in a complex disk by halving and Horner."""
    scale=1<<bits
    b=divisor
    while 2*n>b:
        b*=2
    r,s=scale,0
    for k in range(terms(bits),0,-1):
        r,s=scale-(n*s)//(k*b),(n*r)//(k*b)
    err=4
    while b>divisor:
        r,s=(r*r-s*s)>>bits,(2*r*s)>>bits
        err=2*err+((err*err+scale-1)>>bits)+2
        b//=2
    return r,s,err


def cis(n,divisor,bits):
    # Small lookup tables for high and low bits. No accumulation over nodes.
    u,v=divmod(n,4096)
    a,b,e=exponential(u*4096,divisor,bits)
    c,d,f=exponential(v,divisor,bits)
    return ((a*c-b*d)>>bits,(a*d+b*c)>>bits,
            e+f+((e*f+(1<<bits)-1)>>bits)+2)


def wave(n,divisor,L,guard=0):
    if not n:
        return [FIX<<guard]+[0]*L
    loss=(((2*L+1)*divisor)//n).bit_length()+1
    bits=144+guard+loss*(L+2)
    c,s,e=cis(n,divisor,bits)
    a,b=(s-e)*divisor//n,-((e*-1-s)*divisor//n)
    u,v=(a-c-e)*divisor//n,-((c-e-b)*divisor//n)
    discard=bits-PREC-guard
    vals=[a>>discard,u>>discard]
    width=max(b-a,v-u)
    for j in range(1,L):
        y=(2*j+1)*divisor
        a,b,u,v=u,v,(u*y)//n-b,-((-v*y)//n)-a
        vals.append(u>>discard)
        if v-u>width:
            width=v-u
    demand(width < 1<<discard,'Bessel interval too wide')
    return vals


def slope_wave(n,divisor,L):
    # Independent formula from one more Bessel degree, extra guard bits
    # because the multiplier n/divisor grows with the grid index.
    guard=32
    demand(2*(n+L*divisor)<divisor<<guard, 'derivative precision')
    y=wave(n,divisor,L+1,guard)
    return [(i*divisor*a-n*b)//(divisor<<guard) for i,(a,b) in enumerate(zip(y,y[1:]))]


def moment(k,divisor,K,C,r,L,slices,gamma=0,has_deriv=False,more=None):
    v=K*FIX
    if k==0:
        v+=sum(C.values())*FIX
    else:
        for d,w in C.items():
            n=k*d
            _,s,e=cis(n,divisor,144)
            demand((2*e*divisor) < (n<<(144-PREC)), 'sinc interval too wide')
            v+=w*(((s-e)*divisor)//(n<<(144-PREC)))
    if gamma or (more and more.active):
        c,_,e=cis(k*UNIT,divisor,144)
        demand(2*e<1<<(144-PREC),'phase enclosure')
        v+=gamma*((c-e)>>(144-PREC))
    v*=FIX
    A=[wave(k*d,divisor,L) for d in r]
    if has_deriv:
        A.append(slope_wave(k*UNIT,divisor,L))
    for i,j,mults in slices:
        v-=sum(x*y*z for x,y,z in zip(A[i],A[j],mults))
    if more and more.active:
        v=more.value(v,A,(c-e)>>(144-PREC))
    return v


def lagrange(m):
    """Power coefficients over one central interval with argument in [-1,1]."""
    pts=list(range(1-2*m,2*m,2))
    basis=[]
    common=(1<<(2*m-1))*factorial(2*m-1)
    for x in pts:
        p=[1]
        w=1
        for y in pts:
            if x!=y:
                w*=x-y
                p=[v-y*u for u,v in zip(p+[0],[0]+p)]
        demand(common%w==0,'interpolation scale')
        basis.append([z*(common//w) for z in p])
    return list(zip(*basis)),common


def positive_power(p,depth=0):
    # A real polynomial on [-1,1]. If the simple norm estimate fails, split
    # by substituting (z+sign)/2 via integer Horner at a common power of two.
    if p[0]>sum(abs(x) for x in p[1:]):
        return depth
    demand(p[0]>0 and depth<20,'power polynomial not certified')
    out=depth
    for sign in (-1,1):
        a=[p[-1]]
        for k,x in enumerate(reversed(p[:-1]),1):
            a=[u+sign*v for u,v in zip([0]+a,a+[0])]
            a[0]+=x<<k
        out=max(out,positive_power(a,depth+1))
    return out


def certify(path,upper):
    K,C,r,V,D,deriv,gamma,other=read(path,upper,True)
    n=len(r)
    L=len(V)-1
    slices=[(i,j,[(2*l+1)*(v[i][j] if i==j else v[i][j]+v[j][i])
                  for l,v in enumerate(V)]) for i in range(n) for j in range(i+1)]
    a=sum(Q(abs(w)*UNIT,d) for d,w in C.items())
    # Only the positive part of the diagonal can hurt this lower bound.
    b=sum(Q(sum(abs(z) if i!=j else max(0,z) for z in row)*UNIT*UNIT,r[i]*r[j])
          for i,j,row in slices)
    # Use |j_l(x)| <= 1/sqrt(x^2-l(l+1)) with the worst r,l.
    decay=Q(L*(L+1)*UNIT**2,min(r)**2)
    phase=K
    if deriv:
        even=odd=0
        for l,row in enumerate(deriv):
            d=(2*l+1)*row[-1]
            if l%2:odd+=d
            else:even+=d
            h=sum(Q(abs(z)*(4*l+2)*UNIT,y) for z,y in zip(row,r))
            w=1+l*(l+1)//2
            a+=h+2*w*d
            b+=h*w+d*w*w
        # The adverse phase loss is odd+(even-odd)u^2+|gamma|u, u=|cos t|.
        # Bound each summand separately on the short rational intervals.
        mesh=256
        phase-=max(odd+Q((even-odd)*(i+(even>odd))**2,mesh**2)+Q(abs(gamma)*(i+1),mesh)
                   for i in range(mesh))
        if other.active:
            a,b,phase=other.remote(r,K,gamma,even,odd,a,b)
        demand(phase>0,'large-frequency phase loss')
    def good(t):
        if not deriv:
            return t*t>decay and K>a/t+b/(t*t-decay)
        u=t*t-decay
        v=phase*u-b
        return u>0 and v>0 and v*v>a*a*u and (not other.active or t>=1000)
    high,low=1,0
    while not good(high):
        high*=2
    while high-low>1:
        mid=(low+high)//2
        if good(mid):
            high=mid
        else:
            low=mid
    T=high
    # Each complete entry of the derivative series can be bounded separately
    # using the integral of P_l(u) exp(i t u); no sum-of-squares identity needed.
    weight=sum(abs(w) for w in C.values())
    cost=sum(sum(map(abs,row)) for _,_,row in slices)
    uncertainty=FIX*(2*(weight+abs(gamma))+5*cost)
    m=20 if other.active else 16
    deg=2*m
    deriv_bound=sum(abs(w)*d**deg for d,w in C.items())+sum(
        sum(map(abs,row))*(r[i]+r[j])**deg for i,j,row in slices)
    if deriv:
        extra=list(zip(*deriv))
        deriv_measure=abs(gamma)*UNIT**deg
        for i,col in enumerate(extra):
            mult=[(2*l+1)*(1 if i==n else 2)*w for l,w in enumerate(col)]
            slices.append((n,i,mult))
            for l,w in enumerate(mult):
                scale=2+l*(l+1)//2
                upper_weight=abs(w)*(scale*scale if i==n else scale)
                deriv_measure+=upper_weight*(UNIT+(UNIT if i==n else r[i]))**deg
                uncertainty+=FIX*5*upper_weight
        deriv_bound+=deriv_measure
    if other.active:
        deriv_bound,uncertainty=other.size(K,C,slices,r,deg,gamma)
    # Choose the coarsest grid giving interpolation error < 10^-8 D.
    stride=1
    num=deriv_bound*prod(x*x for x in range(1,deg,2))
    while num*10**8 >= D*factorial(deg)*(2*UNIT*stride)**deg:
        stride+=1
    rem=1+num*FIX**2*other.scale//(factorial(deg)*(2*UNIT*stride)**deg)
    mat,den=lagrange(m)
    debit=den*rem+uncertainty*sum(sum(map(abs,line)) for line in mat)
    print('Independent spectral grid up to',T,'step 1/',stride,
          'order',deg,'power basis with outward rounding',flush=True)
    @lru_cache(maxsize=3*deg)
    def node(k):
        return moment(k,UNIT*stride,K,C,r,L,slices,gamma,bool(deriv),other)
    ring=[node(abs(k)) for k in range(1-m,m)]
    depth=0
    for j in range(T*stride):
        ring.append(node(j+m))
        coeff=[sum(v*x for v,x in zip(line,ring)) for line in mat]
        coeff[0]-=debit
        try:
            depth=max(depth,positive_power(coeff))
        except ArithmeticError as exc:
            raise ArithmeticError('failure on interval %s/%s'%(j,stride)) from exc
        ring.pop(0)
    print('Independent check passed:',T*stride,'intervals, max depth',depth,
          'analytic tail from',T,'bound',upper,flush=True)


if __name__=='__main__':
    if len(sys.argv)==3:
        certify(Path(sys.argv[1]),Q(sys.argv[2]))
    elif len(sys.argv)==1:
        certify(BASE/'strong.json',Q(279,2000))
        certify(BASE/'record.json',Q(1241,10000))
    else:
        raise SystemExit('usage: independent.py [file fraction]')
