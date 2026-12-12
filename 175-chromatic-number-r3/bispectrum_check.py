#!/usr/bin/env python3
"""Exact spherical triple-moment upper bound. No numerical dependencies."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt, lcm, prod as multiply
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent


def need(test, why):
    if not test:
        raise ArithmeticError(why)


def ints(x):
    return type(x) is int or (type(x) is list and all(ints(y) for y in x))


def gram(V, n):
    need(len(V) == n and all(len(r) == n for r in V), "matrix size")
    need(list(map(list, zip(*V))) == V, "symmetry")
    A = [r[:] for r in V]
    last = 1
    for i, row in enumerate(A):
        p = row[i]
        need(p > 0, "positive leading minor")
        for r in A[i + 1:]:
            a = r[i]
            for j in range(i + 1, n):
                r[j], rem = divmod(p * r[j] - a * row[j], last)
                need(rem == 0, "fraction-free determinant")
        last = p


@lru_cache(maxsize=None)
def derivs(l):
    # Coefficients of P_l(1+x), in increasing order of degree, multiplied by 2^l.
    return tuple((1 << (l - k)) * comb(l, k) * comb(l + k, k) for k in range(l + 1))


@lru_cache(maxsize=None)
def pd(l, m):
    return tuple(derivs(l)[i] * factorial(i) // factorial(i - m) for i in range(m, l + 1))


def prod(x, y):
    p = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            p[i + j] += a * b
    return p


def angular(l, k):
    # Columns (1-x^2)^m P_l^(m)(x) P_k^(m)(x) about x=1.
    # All coefficients carry the same factor 2^(l+k).
    cols = []
    for m in range(k + 1):
        poly = prod(pd(l, m), pd(k, m))
        g = [(-1)**m * (1 << (m - j)) * comb(m, j) for j in range(m + 1)]
        cols.append([0] * m + prod(poly, g))
    for s in range(l - k, l + k + 1, 2):
        rem = [Q(z << (l + k - s)) for z in derivs(s)] + [Q(0)] * (l + k - s)
        A = []
        for m, col in enumerate(cols):
            x = rem[m] / col[m]
            A.append(x / (1 + (m != 0)))
            if x:
                rem = [a - x * b for a, b in zip(rem, col)]
        need(not any(rem), "angular identity")
        yield s, A


def norm(l, m):
    return factorial(l + m) // factorial(l - m)


def addpoly(a,b,d=1):
    out=[0]*max(len(a),len(b))
    for j,u in enumerate(a):
        out[j]=u
    for j,u in enumerate(b):
        out[j]+=d*u
    return out


@lru_cache(maxsize=None)
def powplus(n):
    return [comb(n,j) for j in range(n+1)]


@lru_cache(maxsize=None)
def circle_power(n):
    return [comb(n,j//2) if not j%2 else 0 for j in range(2*n+1)]


def transverse(l,m,turn):
    """2^l times the homogenized derivative, plus an extra 2^(l-m)
    in the rotated case. Value and b derivative at (x,0,1)."""
    a,b=[],[]
    for j in range((l-m)//2+1):
        u=l-2*j
        c=(-1)**j*comb(l,j)*comb(2*l-2*j,l)*factorial(u)//factorial(u-m)
        if turn:
            c*=4**j
            h=u-m
            a=addpoly(a,prod(powplus(h),circle_power(j)),c)
            if h:
                b=addpoly(b,prod(powplus(h-1),circle_power(j)),2*h*c)
        else:
            a=addpoly(a,circle_power(j),c)
    return a,b


@lru_cache(maxsize=None)
def cycle_frame(l):
    """Integer numerator and denominator for the cyclic action on harmonics.
    Determine a homogeneous harmonic polynomial by value and normal derivative
    on b=0. The columns in each part are triangular in powers of x."""
    W=2*l+1
    plain=[[0]*W for _ in range(W)]
    rotated=[[0]*W for _ in range(W)]
    re,im=[1],[0]
    dre,dim=[0],[0]
    for m in range(l+1):
        f=1+(m!=0)
        a,_=transverse(l,m,False)
        for k,r in enumerate(a):
            plain[k+m][m]=f*r
            if m:
                plain[l+m+k][l+m]=2*m*r
        a,b=transverse(l,m,True)
        terms=[(m,re,dre)]
        if m:
            terms.append((l+m,im,dim))
        for pos,c,dc in terms:
            for j,u in enumerate(prod(c,a)):
                if u:
                    rotated[j][pos]=f*u
            for j,u in enumerate(addpoly(prod(c,b),prod(dc,a))):
                if u:
                    rotated[l+1+j][pos]=f*u
        # The next power of -1-x+2b + i sqrt(2)(1-x).
        def mulpair(A,B):
            return (addpoly(prod(A,[-1,-1]),prod(B,[1,-1]),-2),
                    addpoly(prod(B,[-1,-1]),prod(A,[1,-1])))
        da,db=mulpair(dre,dim)
        dre,dim=addpoly(da,re,2),addpoly(db,im,2)
        re,im=mulpair(re,im)
    U=[]
    for i,row in enumerate(plain):
        v=rotated[i][:]
        for j,w in enumerate(row[:i]):
            if w:
                v=[a-w*b for a,b in zip(v,U[j])]
        U.append([Q(w,row[i]) for w in v])
    den=lcm(*(x.denominator for row in U for x in row))
    G=[[x.numerator*(den//x.denominator) for x in row] for row in U]
    return G,den<<l


def clique_debits(o,L):
    """Read square tests on the vacant equilateral triangles."""
    shifts=defaultdict(Q)
    cost=[Q(0)]*(L+1)
    if "triangular" not in o:
        return shifts,cost
    scale,tests=o["triangular"]
    need(scale>0 and tests and all(len(w)==(L+1)**2 for w in tests),"triangle tests")
    factor=Q(o["den"],scale*scale)
    transforms=[]
    for l in range(L+1):
        G,den=cycle_frame(l)
        X=[r[l*l:(l+1)**2] for r in tests]
        def rotate(Y):
            return [[sum(a*b for a,b in zip(row,col)) for col in zip(*G)] for row in Y]
        Y=rotate(X)
        Z=rotate(Y)
        need(rotate(Z)==[[a*den**3 for a in row] for row in X],"cyclic rotation")
        transforms.append([(list(zip(*U)),d) for U,d in ((X,1),(Y,den),(Z,den*den))])
    for l in range(L+1):
        for m in range(l+1):
            for si in range(1+(m!=0)):
                i=m+si*l
                eta=Q(1,2) if m and not si else Q(1)
                row=transforms[l][0][0][i]
                cost[l]+=factor*eta*sum(v*v for v in row)/norm(l,m)
                for k in range(m,l+1):
                    j=m+si*k
                    for (left,a),(right,b) in zip(transforms[l],transforms[k]):
                        shifts[l,k,m]+=factor*eta*Q(sum(u*v for u,v in zip(left[i],right[j])),a*b)
    return shifts,cost



def positive_kernel(c,L):
    # The square of sum c_j P_j. Use 2^n to clear denominators.
    n=len(c)-1
    need(0<=2*n<=L and any(c),"square degree")
    b=[0]
    for j,u in enumerate(c):
        b=addpoly(b,derivs(j),u<<(n-j))
    a=prod(b,b)
    # Triangular expansion about 1 of the square in the Legendre basis.
    r=list(map(Q,a))+[Q(0)]*(L-2*n)
    rho=[Q(0)]*(L+1)
    for l in reversed(range(L+1)):
        f=r[l]/derivs(l)[l]
        rho[l]=(1<<l)*f/(2*l+1)
        for j,t in enumerate(derivs(l)):
            r[j]-=f*t
    need(not any(r) and rho[0]>0,"square kernel")
    return [v/rho[0] for v in rho]


def scaled_derivatives(x,M,L):
    # 2^l M^(l-m) P_l^(m)(x/M) at all orders.
    powers=[(x-M)**j for j in range(L+1)]
    denominators=[M**j for j in range(L+1)]
    return [[sum(v*powers[j]*denominators[l-m-j] for j,v in enumerate(pd(l,m)))
             for m in range(l+1)] for l in range(L+1)]


def mixed_debits(o,L,shifts,low):
    if 'localized' not in o:
        return
    coefficients,M,terms=o['localized']
    need(M>0 and terms,"localized scale")
    rho=positive_kernel(coefficients,L)
    w=Counter()
    for mul,kind,x,y,z in terms:
        need(mul>0 and kind in (1,2),"positive mixed weights")
        det=M**3-M*(x*x+y*y+z*z)+2*x*y*z
        need(max(abs(x),abs(y),abs(z))<=M and det>=0,"three unit directions")
        A=scaled_derivatives(x,M,L)
        B=scaled_derivatives(y,M,L)
        if kind==2:
            C=scaled_derivatives(z,M,L)
            for l in range(L+1):
                low[l]+=mul*rho[l]**2*C[l][0]/(2*M)**l
        # The real parts of powers of the complex inner product of the
        # tangent coordinates, scaled by M^(2m).
        a=M*z-x*y
        b=(M*M-x*x)*(M*M-y*y)
        need(b-a*a==M*det,"tangent discriminant")
        v=[1,a]
        for j in range(2,L+1):
            v.append(2*a*v[-1]-b*v[-2])
        for l in range(L+1):
            for k in range(l+1):
                for m in range(k+1):
                    q=A[l][m]*B[k][m]+B[l][m]*A[k][m]
                    w[l,k,m]+=(mul if kind==1 else -mul)*q*v[m]*(1+(m!=0))
    for (l,k,m),u in w.items():
        shifts[l,k,m]-=u*rho[l]*rho[k]/(2*(2*M)**(l+k))



def matrices(o, d):
    B, V = o["B"], o["V"]
    L = len(B) - 1
    need(len(V) == L + 1 and 1 <= L <= 64, "orders")
    shifts,low = clique_debits(o,L)
    mixed_debits(o,L,shifts,low)
    residual = Counter()
    for m in range(L + 1):
        gram(B[m], L + 1 - m)
        gram(V[m], L + 2 - m)
        for l in range(m, L + 1):
            i = l - m
            w = isqrt(norm(l, m))
            # The diagonal and the two appearances of the latitude column in T_m.
            y = sum(v * Q(-1, 2)**k for k, v in enumerate(pd(l, m))) / (1 << l)
            low[l] += Q(w, norm(l, m)) * (w * V[m][i][i] + 2 * y * V[m][i][-1])
    for l in range(L + 1):
        for k in range(l + 1):
            weights = [(1 + (k != l)) * isqrt(norm(l, m)) * isqrt(norm(k, m)) *
                       (B[m][l - m][k - m] - V[m][l - m][k - m]) for m in range(k + 1)]
            weights = [q-(1+(k!=l))*shifts[l,k,m] for m,q in enumerate(weights)]
            for s, coef in angular(l, k):
                value = sum(a * b for a, b in zip(weights, coef))
                if min(s, k) == 0:
                    need((s, k, l).count(0) == 3 or s + k == l, "constant triple")
                    low[l] += d * value
                else:
                    residual[tuple(sorted((l, k, s)))] += value
    # Allocate each uncanceled triple to its two smaller degrees. Bound
    # |X_s| by sqrt((2s+1)*d*a_s), or more simply by (2s+1)*d.
    for (l, k, s), v in residual.items():
        charge = d * (2 * s + 1) * abs(v) / 2
        low[l] += charge
        low[k] += charge
    return low, [a[-1][-1] for a in V], len(residual)


def boolean(o, d):
    K = o["den"] * d
    weights = Counter({Q(1, 2): o["lambda"]})
    count = 0
    for z, b, u, v, points in o["cuts"]:
        n = len(points)
        need(z >= 0 and b >= 0 and n == len(u) and 1 <= n <= 18, "Boolean rows")
        need(len(v) * 2 == n * (n - 1), "number of pairs")
        values = [b]
        for i, p in enumerate(points):
            need(len(p) == 4 and p[-1] > 0 and sum(x*x for x in p[:3]) == p[3]**2,
                 "sphere point")
            row = v[i * (i - 1)//2:i * (i + 1)//2]
            for q, w in zip(points[:i], row):
                t = Q(sum(x*y for x, y in zip(p[:3], q)), p[3]*q[3])
                weights[t] -= z * w
            values += [a + u[i] + sum(w for j, w in enumerate(row) if mask & (1 << j))
                       for mask, a in enumerate(values)]
        need(min(values) >= 0, "Boolean inequality")
        count += len(values)
        K -= z * (sum(u) + b / d)
    K += weights.pop(Q(1), 0)
    return K, {t:w for t,w in weights.items() if w}, count


def plain(vals, x, w, scale):
    # Nonincreasing two-coordinate Legendre energy. Each floor costs
    # b/sqrt(b^2-a^2) in that norm, in units of 1/scale.
    a,b = x.as_integer_ratio()
    if a == -b:
        for i in range(len(vals)):
            vals[i] += (w if i % 2 == 0 else -w) * scale
        return abs(w) * scale
    D = b*b - a*a
    need(D > 0, "height")
    loss = 1 + isqrt(b*b//D)
    p,q = scale,scale*a//b
    vals[0] += w * scale
    for l in range(1,len(vals)):
        vals[l] += w*q - abs(w)*loss*l
        p,q = q,((2*l+1)*a*q-l*b*p)//((l+1)*b)
    size = isqrt(b*(b*(p*p+q*q)-2*a*p*q)//D)+1+len(vals)*loss
    return abs(w)*min(scale, size)


def latitude(vals, m, w, scale):
    # The normalized derivative B_l = 2^m m! P_l^(m)(1/2) / norm(l,m)
    # obeys a nonexpanding recurrence, initialized by B_m=1.
    need(w > 0, "latitude pivot")
    N = len(vals)-1
    S = scale * 10**(len(str(N+m+1))*(m+1))
    u,v = 0,S
    f = norm(m,m)
    den = (S*(2**m)*factorial(m))**2
    for l in range(m,N+1):
        vals[l] -= (w*scale*f*(abs(v)+2*(l-m))**2 + den - 1)//den
        u,v = v, ((2*l+1)*v-2*(l-m)*u)//(2*(l+m+1))
        f = f*(l+1+m)//(l+1-m)
    # For l>N integrate the absolute value of the Laplace representation.
    # The factorial quotient is a decreasing product and pi < 4.
    n = N+1
    quotient = Q(multiply(range(n+1,n+m+1)),multiply(range(n-m+1,n+1)))
    return w*scale*Q(8,3*n)*Q(4,3)**m*quotient


def verify(path=HERE/"sphere_triples.json", d=Q(2463,10000)):
    o = json.loads(Path(path).read_text())
    need(set(o)-{"triangular","localized"}=={"den","end","lambda","cuts","B","V"} and all(ints(i) for i in o.values()),
         "certificate format")
    N,D = o["end"],o["den"]
    need(D>0 and len(o["B"]) <= N <= 200000 and 0<d<1, "bounds")
    low, stars, ntrip = matrices(o,d)
    K, weights, count = boolean(o,d)
    scale = 10**28
    vals = [(scale*K)//1]*(N+1)
    tail = sum(plain(vals,x,w,scale) for x,w in weights.items())
    tail += sum(latitude(vals,m,w,scale) for m,w in enumerate(stars))
    for l,v in enumerate(low):
        vals[l] += (-scale*v)//1
    vals[0] -= D*scale
    least = min(vals)
    need(least>0, ("finite harmonic deficit",vals.index(least),Q(least,D*scale)))
    need(scale*K > tail, ("analytic tail",Q(scale*K-tail,D*scale)))
    print("Spherical triple bound", d, "checked with", 2*len(stars), "positive matrices,",
          ntrip, "symmetric moments,", count, "Boolean masks and all degrees through", N,
          "plus analytic tail.",flush=True)
    return Q(least,D*scale), (scale*K-tail)/(D*scale)


if __name__=="__main__":
    if len(sys.argv)==3:
        verify(sys.argv[1],Q(sys.argv[2]))
    else:
        verify()

