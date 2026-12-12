#!/usr/bin/env python3
"""Track 184. Python >= 3.10, standard library only. Run python3 verify_final.py.
Bit 0 represents +1, bit 1 represents -1. All entropy is in bits.
All numerical comparisons use integers, rationals or outward dyadic bounds.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, prod, isqrt, factorial, gcd
from random import Random
from itertools import product, permutations, combinations, combinations_with_replacement


if not __debug__:
    raise RuntimeError("Run without -O: assertions are part of the certificate")
rng = Random(184)
BITS = 144
UNIT = 1 << BITS


@lru_cache(maxsize=180000)
def log_bounds(x,guard=0):
    """Outward bounds on 2**BITS * log2(x). Extra fractional digits near 1."""
    x = Q(x)
    assert x > 0
    a, b = x.as_integer_ratio()
    extra = max(0,b.bit_length()-abs(a-b).bit_length()-8) if a!=b else 0
    extra = max(extra,guard)
    j = a.bit_length() - b.bit_length()
    if j >= 0:
        b <<= j
    else:
        a <<= -j
    if a < b:
        j -= 1
        a *= 2
    assert b <= a < 2*b
    if a == b:
        return j*UNIT, j*UNIT
    prec = 2*(BITS+extra) + 48
    while True:
        t = 1 << prec
        lo, hi = a*t//b, (a*t+b-1)//b
        z = j
        for _ in range(BITS+extra):
            lo, hi = lo*lo//t, (hi*hi+t-1)//t
            z *= 2
            if lo >= 2*t:
                z += 1
                lo, hi = lo//2, (hi+1)//2
            elif hi >= 2*t:
                break  # uncertain digit, repeat with more guard bits
        else:
            return (Q(z,1<<extra),Q(z+1,1<<extra)) if extra else (z,z+1)
        prec *= 2


def bounds(terms,guard=0):
    """Enclose sum c*log2(x). Terms with zero mass are omitted by the caller."""
    lo = hi = Q(0)
    for c, x in terms:
        if not c:
            continue
        a, b = log_bounds(x,guard)
        if c < 0:
            a, b = b, a
        lo += c*a
        hi += c*b
    return lo/UNIT, hi/UNIT


def log_identity(terms):
    """Test exact equality via gcd splitting. Never form huge rational powers."""
    coeff = Counter()
    for c,x in terms:
        if c:
            assert x>0 and isinstance(x,(int,Q))
            coeff[x.numerator] += c
            coeff[x.denominator] -= c
    while True:
        coeff = Counter({x:v for x,v in coeff.items() if v and x!=1})
        if not coeff:
            return True
        match = next(((a,b,gcd(a,b)) for a,x in coeff.items() if x>0
                      for b,y in coeff.items() if y<0 and gcd(a,b)>1),None)
        if match is None:
            return False
        a,b,d = match
        u,v = coeff.pop(a),coeff.pop(b)
        coeff[a//d] += u
        coeff[b//d] += v
        coeff[d] += u+v


def check_log_nonnegative(terms):
    terms = list(terms)
    lo,hi = bounds(terms)
    if lo<0:
        assert hi>=0
        if not log_identity(terms):
            assert bounds(terms,guard=512)[0]>=0


def enc(interval, digits=30):
    a, b = interval
    assert 0 <= a <= b and b-a < Q(1, 10**digits)
    s = 10**digits
    def fmt(z):
        return f'{z//s}.{z%s:0{digits}d}'
    return '[' + fmt(int(a*s)) + ', ' + fmt(-((-b*s)//1)) + ']'


def wht(values):
    a = list(values)
    N = len(a)
    assert N and N & (N-1) == 0
    d = 1
    while d < N:
        for i in range(0, N, 2*d):
            for j in range(i, i+d):
                x, y = a[j], a[j+d]
                a[j], a[j+d] = x+y, x-y
        d *= 2
    assert sum(t*t for t in a) == N * sum(t*t for t in values)
    return a


def uniform(f):
    N = len(f)
    assert all(t in (-1, 1) for t in f)
    W = wht(f)
    assert sum(t*t for t in W) == N*N
    I = Q(sum(s.bit_count()*t*t for s, t in enumerate(W)), N*N)
    changes = sum(f[x] != f[x ^ (1 << i)] for i in range(N.bit_length()-1)
                  for x in range(N) if not (x >> i) & 1)
    assert I == Q(2*changes, N)
    hist = Counter(map(abs, W))
    H = bounds((Q(c*a*a, N*N), Q(N*N, a*a)) for a, c in hist.items() if a)
    return W, I, H


def char(mask, x):
    return 1-2*((mask & x).bit_count() & 1)


def exp_bounds(x):
    """Positive exponential by Taylor, summed to degree 70, geometric tail."""
    x = Q(x)
    if x < 0:
        l, u = exp_bounds(-x)
        return 1/u, 1/l
    assert x < 72
    term = total = Q(1)
    for k in range(1,71):
        term *= x/k
        total += term
    return total, total + term*x/71/(1-x/72)


@lru_cache(maxsize=40000)
def root_bounds(x, degree=2, unit=UNIT):
    """Rational enclosure by integer roots on a dyadic mesh."""
    x = Q(x)
    assert x >= 0 and degree >= 2
    z = int(x * unit**degree)
    if degree == 2 or not z:
        t = isqrt(z)
    elif degree <= 16:
        t = 1 << ((z.bit_length()+degree-1)//degree)
        while True:
            new_t = ((degree-1)*t + z//(t**(degree-1)))//degree
            if new_t>=t:
                break
            t = new_t
    else:
        lo, hi = 0, 1 << ((z.bit_length()+degree-1)//degree)
        while lo+1 < hi:
            mid = (lo+hi)//2
            if mid**degree <= z:
                lo = mid
            else:
                hi = mid
        t = lo
    assert t**degree <= z < (t+1)**degree
    return Q(t, unit), Q(t if t**degree == x*unit**degree else t+1, unit)


EL, EU = exp_bounds(1)
LL, LU = Q(log_bounds(EL)[0],UNIT), Q(log_bounds(EU)[1],UNIT)  # log2(e)
NL, NU = 1/LU, 1/LL                                       # ln(2)


@lru_cache(maxsize=60000)
def nlog(x):
    """Outward natural logs, with denominators kept small."""
    a, b = log_bounds(x)
    # Preserve the extra relative precision when x is extraordinarily close to 1.
    more = max(a.denominator,b.denominator)
    return (Q((more*a*(NL if a >= 0 else NU))//1, UNIT*more),
            Q(-((-more*b*(NU if b >= 0 else NL))//1), UNIT*more))


def nlo(x):
    return nlog(x)[0]


def nhi(x):
    return nlog(x)[1]


def loglo(x):
    return Q(log_bounds(x)[0], UNIT)


def loghi(x):
    return Q(log_bounds(x)[1], UNIT)


def high_pivot_certificate(u0, target):
    """Cover rho in [u0,1] in the one-bit removal inequality."""
    assert 0<u0<HALF
    x = u0
    count = 0
    # Double until 1/2, then use s(1) and the uniform ratio bound.
    while x<1:
        y = min(2*x,HALF) if x<HALF else Q(1)
        s = 2 if y==1 else -2*y*nlo(y)/(1-y)
        a = 1/(x*(1-x)) if x<HALF else Q(4)
        assert s+3+2*nhi(Q(2,3)+root_bounds(a)[1]) < target*NL,(u0,x,y)
        count += 1
        x=y
    return count


# Cumulative rank comparison. C bounds sqrt(8/pi), D bounds 2 sqrt(pi).
RK_C=Q(399,250)
RK_D=Q(1773,500)
RK_U=2*RK_C/root_bounds(10)[0]
RK_L=2*RK_C/root_bounds(10)[1]


def rank_pi_test():
    def atan(y,N):
        return sum((-1)**i*y**(2*i+1)/(2*i+1) for i in range(N))
    pi=lambda N:4*(atan(HALF,N)+atan(Q(1,3),N))
    assert pi(20)>Q(3141,1000) and pi(21)<Q(1571,500)
    assert Q(3141,1000)*RK_C**2>8 and 4*Q(1571,500)<RK_D**2


@lru_cache(maxsize=4096)
def cut_fg(t,tail=False):
    """F upper and H lower. On the tail, t=2/s."""
    if tail:
        assert 0<=t<=1
        F,H=cut_fg(Q(2))
        return F+RK_U*(1-t)/2, H-4*nhi(t)-RK_D*(1-t)/2 if t else None
    assert 0<=t<=2
    F0=sum((-1)**(j+1)*t**(2*j-1)/((2*j-1)*factorial(j)) for j in range(1,18))
    H0=2*sum((-1)**(j+1)*t**(2*j)/((2*j+1)*j*factorial(j)) for j in range(1,19))
    return RK_U*F0,H0


def tangent_cert(A,B,target,column):
    """Use a tangent to the concave remainder on w in [0,1].
    The binary search merely selects a tangent. Only its endpoint tests matter."""
    den=4096
    lo=0
    hi=den
    tiny=Q(1,1024)
    while hi-lo>1:
        idx=(hi+lo)//2
        w=Q(idx,den)
        if column:
            deriv=2*(nhi((1-w)/w)+nhi(1+1/(w+tiny))-1/(1+w+tiny))
        else:
            deriv=3*(nhi((1+w)/(2*w))-1/(1+w))
        if B+deriv<0:
            hi=idx
        else:
            lo=idx
    z=Q(max(1,lo),den)
    for w in (0,1):
        if column:
            remainder=2*(-w*nlo(z)-(1-w)*nlo(1-z)
                         +(w+tiny)*nhi(1+1/(z+tiny))+(z-w)/(1+z+tiny))
        else:
            remainder=3*(w*nhi((1+z)/(2*z))+(z-w)/(1+z))
        if A+B*w+remainder>=target*NL:
            return False
    return True


def cut_certificate(A,B,target,column=False):
    done=0
    stack=[(Q(0),Q(2),False),(Q(0),Q(1),True)]
    while stack:
        x,y,tail=stack.pop()
        assert 0<=x<y and y-x>=Q(1,2**18),(x,y,tail,target)
        # F,H both increasing as functions of s, tail parameter reversed.
        F=cut_fg(x if tail else y,tail)[0]
        H=cut_fg(y if tail else x,tail)[1]
        m=2 if column else 1
        if tangent_cert(A+m*F,B+m*(F-H),target,column):
            done+=1
        else:
            z=(x+y)/2
            stack.extend([(x,z,tail),(z,y,tail)])
    return done


def gate_parameters(m,counts=False):
    if counts:
        assert m==1
        return Q(5,2),Q(6,5),Q(7,2),Q(3,5),Q(1,32),Q(41,4)
    if m==1:
        return Q(10),Q(11,10),Q(33,10),Q(7,10),Q(1,104),Q(23,2)
    assert m>=2
    return Q(25,2),Q(26,25),Q(63,20),Q(17,20),Q(1,384),Q(57,5)


def rank_model_test(lo,hi,W,J,pay):
    # Evaluate an upper bound on the actual right side of (R2).
    if not hi:
        assert pay==0
        return
    assert 0<2*W<=J
    alpha=W/J
    sl=lo*alpha/(RK_C*root_bounds(10)[1])
    su=hi*alpha/(RK_C*root_bounds(10)[0])
    # Round the input interval outwards before the order-18 polynomial.
    den=1<<200
    sl=Q((sl*den)//1,den)
    su=Q(-((-su*den)//1),den)
    F=cut_fg(2/su,True)[0] if su>2 else cut_fg(su)[0]
    H=cut_fg(2/sl,True)[1] if sl>2 else cut_fg(sl)[1]
    assert pay<=J*F-W*H
    assert W*W*lo<=J*J*RK_C**2


def multiplier(A,t):
    return 1/A**3-t*(1/(A**2*(A+1))+1/(A*(A+1)**2))+t*t/(A*(A+1)*(A+2))


def reference_h(c,t):
    return tuple(max(e*multiplier(c,t)-1/c**3,e*multiplier(1+c,t))
                 for e in exp_bounds(c*t))


def profile_certificate(m,counts=False):
    """Three closed-interval tangent bounds for (R6)."""
    V,c,b,t,u,target = gate_parameters(m,counts)
    count = high_pivot_certificate(u,target+2*loglo(m))
    assert (V*(c-1) == (HALF if counts else Q(1,m)))
    assert 0<t<1 and b>3 and c>=1
    K = 4+8/(b-3)
    v = b*b+K*t/(m*m*V)
    B = V*exp_bounds(t)[1]/t
    hlo,h = reference_h(c,t)
    assert hlo>0
    for j in range(25):
        a = c+j
        assert multiplier(a,t)>multiplier(a+1,t)>0
        # Independently integrate the polynomials, coefficient by coefficient.
        poly = [Q(1)/a]
        for _ in range(2):
            poly = [((poly[l] if l<len(poly) else 0)-(poly[l-1] if l>0 else 0))/(a+l)
                    for l in range(len(poly)+1)]
        assert sum(d*t**l for l,d in enumerate(poly)) == multiplier(a,t)
    S=-2*u*nlo(u)/(1-u)
    H=-nlo(1-3*u*(1-u))
    steps=cut_certificate(S+nhi(B*v),S+nhi(h*(1+c)**3)+H,target)
    return count,steps


def singleton_certificate():
    stack = [(Q(0), Q(1))]
    count = 0
    while stack:
        x,y = stack.pop()
        assert 0<=x<y<=1 and y-x>=Q(1,2**32)
        s = 2 if y==1 else -2*y*nlo(y)/(1-y)
        z = max(x,min(Q(1,2),y))
        H = -nlo(1-3*z*(1-z))
        if 2*s+H<Q(87,20):
            count += 1
        else:
            c=(x+y)/2
            stack.extend([(x,c),(c,y)])
    return count



def high_singleton(y):
    return Q(2) if y==1 else 4*nhi(y)/(y*y-1)


@lru_cache(maxsize=50000)
def triangular_cost(m,x,up=True):
    """The normalized loss b_m(x) in (E'), extended to signed m,x."""
    assert -1<=m<=1
    if m==-1:
        return triangular_cost(1,-x,up)
    if m==1:
        # Only the limit with nonnegative x is needed.
        assert x>=0
        z=x+1+2*(nhi if up else nlo)(x+1)
        if x!=1:
            z+=(x-1)**2*(nhi if up else nlo)(abs(x-1)/(x+1))/2
        return z
    def G(x,high):
        return 2*x*x*(nhi if high else nlo)(abs(x)) if x else Q(0)
    return ((1+m)*G(x+1,up)+(1-m)*G(x-1,up)-2*G(x+m,not up))/(2*(1-m*m))


def pivotal_intervals(m,u,k):
    assert 0<=m<=1 and u>1
    if high_singleton(u)+triangular_cost(m,u)>=k:
        return 0
    pending=[(Q(1),u)]
    count=0
    while pending:
        lo,hi=pending.pop()
        if high_singleton(lo)+triangular_cost(m,hi)<k:
            count+=1
        else:
            if hi-lo<Q(1,2**15) or high_singleton(hi)+triangular_cost(m,hi)>=k:
                return 0
            center=(lo+hi)/2
            pending.extend([(lo,center),(center,hi)])
    return count


def transfer_certificate():
    """Cover both polynomial barriers and all high-pivot subintervals.
    All t derivatives in the paper are given separately from the
    coefficients, which are parametrized by x=t/ln(2)."""
    assert Q(256,127)==2/(1-Q(1,128))
    assert 1/EU>Q(1,6) and 2*nlo(3)>1
    assert 2*NU+4< Q(35,4)*NL
    assert 2+4*LL>Q(777,100) and 2+4*LU<Q(778,100)
    assert Q(15,2)+Q(17,8)==Q(77,8)
    assert Q(15,2)+Q(11,10)+Q(3,20)==Q(35,4)
    assert Q(3,2)*4*2>2**2  # regular u' has negative discriminant
    def a(x,upper):
        return (nhi if upper else nlo)(Q(480,11))+(NU if upper else NL)*(2*x+(2*x-x*x)/9)
    def b(x,upper):
        return (nhi if upper else nlo)(Q(40,9))+(NU if upper else NL)*(4*x/5-9*x*x/40)
    def As(x):
        return Q(2,5)+(x+x*x)/2
    def k(x,reg):
        tail=11*x/10+Q(3,20)*(1-(1-x)**5) if reg else (
            17*x/8+x*(1-x)*(Q(3,20)-x/25))
        return Q(15,2)+tail
    def kp(x,reg):
        if reg:
            return Q(11,10)+Q(3,4)*(1-x)**4
        return Q(17,8)+(1-2*x)*(Q(3,20)-x/25)-x*(1-x)/25
    def cut(x,reg):
        return Q(46,25)+(2*x-x*x+x**3/2 if reg else 5*x/2)
    def A(x,reg):
        return 1/(2+6*x) if reg else Q(5)
    def kap(z):
        return (1+z)*nhi(1+1/z)-1
    def d(z):
        return (1+z)*nhi(1+z)-z*nlo(z)
    @lru_cache(maxsize=16384)
    def power(x,upper):
        if not x or x==1:
            return 1+x
        # The dyadic powers are taken on a 144-bit mesh.
        u=2*x
        y=2*power(u-1,upper) if u>1 else power(u,upper)
        return root_bounds(y)[upper]
    def check(l,h):
        B=2+Q(2,9)*(power(1-l,True)-1)
        # a' majorizes B pointwise by the secant of 2**(1-x).
        if Q(4,5)-9*h/20<=kap(As(l))+max(0,B+1+nhi(As(h))+b(h,True)-a(l,False)):
            return None
        M=min(Q(1),Q(-((-(power(h,True)-1)*(1<<22))//1),1<<22))
        counts=[]
        for reg in (False,True):
            KL=k(l,reg)*NL
            KU=k(h,reg)*NU
            if not (0<kp(h,reg)<=kp(l,reg)):
                return None
            g=1/(cut(l,reg)**2-1)
            gmin=1/(cut(h,reg)**2-1)
            w=Q(0)
            if reg:
                if KL<=a(h,True):
                    return None
                w=((KL-a(h,True))/b(h,True)-g)/(1+g)
                wm=((KU-a(l,False))/b(l,False)-gmin)/(1+gmin)
                if not 0<w<=wm<1:
                    return None
            P=B+kap(A(h,reg))*g
            add=P+d(A(l,reg))-KL
            if P+max(w*add,add)>=kp(h,reg):
                return None
            z=pivotal_intervals(M,cut(h,reg),KL)
            if not z:
                return None
            counts.append(z)
        return counts
    cells=[(Q(0),Q(1))]
    total=0
    piv=[0,0]
    maxden=1
    while cells:
        l,h=cells.pop()
        assert h-l>=Q(1,4096),(l,h)
        counts=check(l,h)
        if counts:
            total+=1
            maxden=max(maxden,1/(h-l))
            for i,z in enumerate(counts):
                piv[i]+=z
        else:
            mid=(l+h)/2
            cells.extend([(l,mid),(mid,h)])
    print(f"   simultaneous transfer: {total} intervals, finest 1/{maxden}, {piv[0]} + {piv[1]} pivotal intervals, C + 17/8 and regular 35/4 certified")


    # Adversarial scalar checks of the two-point entropy inequality,
    # including both double zeros and the almost fair regime.
    for p in (Q(1,2**155),Q(1,101),Q(1,5),Q(3,8),HALF-Q(1,2**134),HALF):
        q=1-p
        for t in (Q(0),Q(1,3),Q(1),1+Q(1,2**106),Q(2),q/p,3*q/p):
            m=p*t*t+q
            terms=[(m,m)]
            if t:
                terms.append((-p*t*t,t*t))
            if p==q:
                if t!=1:
                    la=precise_loge()[0]
                    assert 2*la*p*q*(t-1)**2+bounds(terms,guard=512)[0]>=0
            else:
                terms.append((p*q*(t-1)**2/(q-p),q/p))
                check_log_nonnegative(terms)
    # The denominator in the transfer differential, by a comparison
    # of logarithms, against the upper enclosure of e.
    for x in [Q(1,2**300),Q(1,6),Q(4,3),Q(2),Q(10**60)]:
        check_log_nonnegative([(1+1/x,1+x),(-1,EU+x)])


def fair_plus_certificate():
    q=Q(3,10)
    r=lambda j:Q(comb(j,j//2),2**j)
    u=r(6)/(1-q*sum(r(i)-r(6) for i in range(6)))
    assert u==Q(50,103) and 2+loghi(3)+2/(1-u)<Q(15,2)
    for a,d in [(q,Q(1,6))]:
        assert 3+nhi(1/a-d)-2*a*nlo(a)/(1-a)<Q(15,2)*NL
    assert 2*(loghi(24+2*EU)+2*LU)*Q(8192,4095)+Q(17,8)<Q(133,4)
    assert 2*Q(4096,4095)==Q(8192,4095)
    print("   fair zero-gap and pivotal inequalities, corrected constant 7.5 certified")


def fair_plus_test(f,P,I,V):
    n=len(f).bit_length()-1
    q=Q(3,10)
    assert sum(P)==1 and V>0
    H=[(a,1/a) for a in P[1:] if a]
    assert bounds(H)[1]<=Q(15,2)*(I-V)
    rho=[sum(a for S,a in enumerate(P) if S>>j&1) for j in range(n)]
    if max(rho)<=q*V:
        assert V<=sum(Q(comb(j,j//2),2**j)*r for j,r in enumerate(rho))
        assert V<=Q(50,103)*I
        return 0
    cuts=0
    for i,r in enumerate(rho):
        if r<=q*V or r==1:
            continue
        bit=1<<i
        J=r*(1-r)
        assert r*r==P[bit] and V-r<=J/max(q,r)
        # Compare actual paired and singleton entropy loss to the
        # integral majorant after averaging over all nonempty pairs.
        costs=H[:]
        removed=Q(0)
        for t in (0,bit):
            g=[v for x,v in enumerate(f) if x&bit==t]
            W,d,_=uniform(g)
            removed+=HALF*(d-1+Q(W[0]**2,len(g)**2))
            costs.extend((-Q(a*a,2*len(g)**2),Q(len(g)**2,a*a))
                         for a in W[1:] if a)
        assert removed+J==I-V
        T=1/max(q,r)
        ub=(3+nlo(T-Q(1,6))-2*r*nhi(r)/(1-r))*LL*J
        ub_high=(3+nhi(T-Q(1,6))-2*r*nlo(r)/(1-r))*LU*J
        assert bounds(costs)[1]<=ub and ub_high<=Q(15,2)*J
        cuts+=1
    return cuts



def certify_constants():
    for x in (Q(1),Q(3,2),Q(4,7),Q(15,16),Q(65537,7),Q(1,2**300)):
        l,h = log_bounds(x)
        assert log_bounds(1/x) == (-h,-l) and 0 <= h-l <= 1
    assert 2 < EL < EU < 3 and Q(4,3) < LL < LU < 2
    assert 0 < NU-NL < Q(1,2**140)
    assert log_identity([(2,Q(3,5)),(1,Q(25,9))])
    assert not log_identity([(2,Q(3,5)),(1,Q(24,9))])
    assert Q(4*2*(1+1)**2,(1+2)**3)==Q(32,27)
    assert 3*NL>1 and 2*LL>2
    assert Q(1,2)*EL**2>3 and 3*Q(1,2)*LL>=2
    # Derivative and pair estimates, shifted ranks, Gaussian integral tail.
    print("   singleton and centering certificate (intervals):", singleton_certificate())
    assert Q(87,20)>2+Q(3,2) and 12+16*Q(3,2)==36
    assert (Q(87,20)+Q(2,3))*LU+loghi(36)<Q(25,2)
    assert (Q(87,20)+1)*LU+loghi(9)<11
    rank_pi_test()
    assert high_pivot_certificate(Q(1,128),Q(59,5))==7
    assert Q(3,4)+Q(1,2) == Q(5,4)
    assert Q(10,4)==Q(5,2) and Q(5,4)*10==Q(25,2)
    print("C  gate certificates (pivot intervals, rank intervals):",
          "23/2", profile_certificate(1), "57/5 + 2 log2 m", profile_certificate(2),
          "41/4 + log2 q", profile_certificate(1,True))
    # Weighted-column certificate, old and new.
    column_certificate()
    assert 8+Q(2*68,256) <= 9 and Q(4,256)==Q(1,64)
    assert Q(81,4)+6 < 27 and 2*root_bounds(2)[1] < 3
    assert loghi(9)+2*LU < 8 and 2*(58+8*8)==244 and 2*8*3==48
    # Overlap and finite-width constants.
    assert 16+24 == 40 and 3*EU*481 < 4096
    assert root_bounds(4*EU/240)[1]+root_bounds(Q(1,10),3)[1] < Q(17,25)
    assert (Q(87,20)*LU+1+loghi(40)+
            2*(13+2*LU+2*LU/EL+2*loghi(40)+Q(34,5)*LU)) < 88
    assert 2*nhi(36)+2+nhi(9) < 17*NL
    assert 3+nhi(64)+4/EL < 13*NL and 6+14/EL < 17*NL
    # First-success lists, tree protocols, moments and composition
    assert Q(16,3)*LL>7 and Q(17,25)+Q(1,32)<=Q(18,25)
    clist = 13+LU+2*LU/EL+2*loghi(40)+5+Q(3,2)+(Q(3,2)+Q(1,64))*LU
    assert Q(87,20)*LU+1+loghi(40)+2*(clist+(11+LU)*Q(18,25)*LU)<109
    # T1, on x=8+log r >=8. E's high-pivot ratio and both tangent estimates.
    assert 2/(1-Q(1,128))<Q(3,2)**2 and 5*LU+2<10
    assert LU<Q(3,2) and 8*3-16 <= Q(3,2)*(8-2)
    assert Q(4*(3+3),8*(8-2))==HALF and LU<3
    assert Q(2,8)==Q(1,4) and Q(1,4)*2**0==Q(1,4)
    assert 5*EU/64<HALF and 8*EU/Q(5,2)<9
    assert 8*root_bounds(64,8)[1]*root_bounds(28,4)[1]<36 and 2*(6+1)<=14
    assert Q(18,25)*(11+LU)/(32-11-LU)<1 and 2*root_bounds(40,8)[1]<4
    # Nested activation, path-wise rarity, survival, and the final two charges.
    assert 4*root_bounds(4*EU/240)[1]<1
    assert 6*root_bounds(Q(1,10),3)[1]+(1+LU)/32<3
    assert Q(87,20)*LU+loghi(28)+2*(13+2*LU/EL+LU)<43
    assert 2*(2*(1+LU)+LU/32+5+2*loghi(40)+4*LU)<53
    assert 2+2*4==10 and 2*9==18
    # Conditional slices and score thresholds, including overlapping parities.
    assert 4*4+12==28 and 28*4==112 and 112<2**8 and 2*10+HALF<=21
    assert 2*LU<loglo(28)+HALF
    assert 2*LU+2+loghi(28)+HALF<Q(41,4)
    assert Q(41,4)+loghi(28)+HALF<Q(1556,100)
    assert 4*LU+2<Q(39,5) and 6*LU+2+Q(17,8)<Q(1279,100)
    assert 1+Q(256,127)==3+Q(2,127)
    assert (3+Q(2,127))*(2+6*LU)+Q(17,8)<35
    assert 2*(loglo(24+2*EL)+2*LL)*Q(8192,4095)>21
    transfer_certificate()
    fair_plus_certificate()
    # Gini estimate, modified coefficients and the two program constants.
    factor = 1-root_bounds(HALF,9)[1]
    assert 4<54*factor
    c=root_bounds(4**4*6**5,9)[1]+6*root_bounds(16,3)[1]
    assert 3+3*root_bounds(2)[1]*c/factor<1170
    assert 3+6*root_bounds(2)[1]*(6+6*root_bounds(8)[1])<200
    for G,g,m,t in [(54,8,42,36),(1170,200,62,55)]:
        assert Q(17,8)+Q(9,2)*(loghi(2*G)+2*Q(4097,4095))<m
        B=loghi(2*g)+2*Q(4097,4095)
        assert 4*B<=51 and 4*B+9+Q(17,8)<t
    assert 2*Q(4096,4095)-1==Q(4097,4095)
    assert Q(14,9)*Q(1,7)==Q(2,9) and Q(9,2)*Q(10,9)==5
    print("   pair, pivot, column, overlap, list, tree, transfer, local-score, martingale and program constants certified")


def products(a, b):
    # product of a_i on zero bits and b_i on one bits
    vals = [Q(1)]
    for x, y in zip(a,b):
        vals = [v*x for v in vals] + [v*y for v in vals]
    return vals


def normalized(values, q):
    """U(S) = hat_mu(S)/sqrt(v_S), exact vs the rational product law."""
    N = 1 << len(q)
    assert len(values) == N
    a = list(map(Q, values))
    for i, t in enumerate(q):
        d = 1 << i
        for j in range(N):
            if not j & d:
                u, v = a[j], a[j+d]
                a[j], a[j+d] = (1-t)*u+t*v, (u-v)/2
    return a


def energy(f, mu, q):
    return [t*sum(mu[x]*(f[x]-f[x | (1 << i)])**2
                  for x in range(len(f)) if not x & (1 << i))
            for i,t in enumerate(q)]


def profile(f, q):
    n = len(q)
    assert len(f) == 1 << n and all(x in (-1,1) for x in f)
    assert all(0 < t < 1 and isinstance(t,Q) for t in q)
    mu = products([1-t for t in q],q)
    v = [4*t*(1-t) for t in q]
    nu = products([1]*n,v)
    u = normalized(f,q)
    P = [a*a*b for a,b in zip(u,nu)]
    assert sum(P) == 1 and all(abs(x) <= 1 for x in u)
    assert sum(mu[x]*f[x] for x in range(len(f))) == u[0]
    ii = energy(f,mu,q)
    assert all(sum(P[s] for s in range(len(P)) if s & (1 << i)) == w
               for i,w in enumerate(ii))
    if all(t == Q(1,2) for t in q):
        assert [x*len(f) for x in u] == wht(f)
    Hp = bounds((p,nu[s]/p) for s,p in enumerate(P) if s and p)
    return mu,nu,u,P,ii,Hp


def compose(outer, kids):
    n = [len(g).bit_length()-1 for g in kids]
    ans = []
    for x in range(1 << sum(n)):
        y = 0
        for i,(g,d) in enumerate(zip(kids,n)):
            if g[x & ((1 << d)-1)] == -1:
                y |= 1 << i
            x >>= d
        ans.append(outer[y])
    return ans


def composition_test():
    maj = [1 if x.bit_count()<2 else -1 for x in range(8)]
    for g in (maj, [char(7,x) for x in range(8)], [1,-1],
              [1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1,1,-1,-1]):
        W,I,H = uniform(g)
        assert not W[0]
        n = len(g).bit_length()-1
        F = compose(g,[g]*n)
        Z,K,L = uniform(F)
        assert not Z[0] and K == I*I
        for s,z in enumerate(Z):
            blocks = [(s >> (n*i)) & (len(g)-1) for i in range(n)]
            J = sum(1 << i for i,t in enumerate(blocks) if t)
            # Exact signed factorization certifies entropy additivity.
            assert Q(z,len(F)) == Q(W[J],len(g))*prod(Q(W[t],len(g)) for t in blocks if t)
        assert L[0] <= (1+I)*H[1] and L[1] >= (1+I)*H[0]
        if I == 1:
            assert H == (0,0)
        else:
            assert Q(I+1,K) == (1-I**(-2))/(I-1)
    for it in range(12):
        sizes = [2,3,2]
        kids = [[1,-1]+[rng.choice([-1,1]) for _ in range((1 << n)-2)] for n in sizes]
        laws = [[rng.choice([Q(1,2),Q(1,97),Q(5,6)]) for _ in range(n)] for n in sizes]
        child = [profile(g,q) for g,q in zip(kids,laws)]
        outer = [rng.choice([-1,1]) for _ in range(8)]
        r = [(1-c[2][0])/2 for c in child]
        _,nv,ou,op,oi,oh = profile(outer,r)
        _,nu,fu,fp,fi,fh = profile(compose(outer,kids),sum(laws,[]))
        for s in range(len(fp)):
            t = [(s >> sum(sizes[:i])) & ((1 << k)-1) for i,k in enumerate(sizes)]
            J = sum(1 << i for i,z in enumerate(t) if z)
            assert fu[s] == ou[J]*prod(child[i][2][z] for i,z in enumerate(t) if z)
            assert fp[s] == op[J]*prod(child[i][3][z]/nv[1 << i] for i,z in enumerate(t) if z)
        weights = [t/nv[1 << i] for i,t in enumerate(oi)]
        assert sum(fi) == sum(w*sum(c[4]) for w,c in zip(weights,child))
        assert fp[0] == op[0]
        pred = tuple(oh[j]+sum(w*c[5][j] for w,c in zip(weights,child)) for j in range(2))
        assert fh[0] <= pred[1] and fh[1] >= pred[0]
    print("   composition: 4 balanced powers and 12 biased heterogeneous substitutions passed")


def prefixes(q, orders):
    p = [min(t,1-t) for t in q]
    def cumulative(order):
        out = [None]*len(p)
        acc = Q(0)
        for i in order:
            acc += p[i]
            out[i] = acc
        assert None not in out
        return out
    rs = [cumulative(o) for o in orders]
    ordered = sorted(range(len(q)),key=lambda i:min(r[i] for r in rs))
    P = cumulative(ordered)
    assert all(P[i] <= len(orders)*r[i] for r in rs for i in ordered)
    return ordered, P



HALF = Q(1,2)


def bits(x):
    while x:
        i = x & -x
        yield i.bit_length()-1
        x -= i


def subs(s):
    v = s
    while True:
        yield v
        if not v:
            return
        v = (v-1)&s


def superset_sum(arr):
    out = arr[:]
    d = 1
    while d < len(out):
        for i in range(len(out)):
            if not (i&d):
                out[i] += out[i+d]
        d *= 2
    return out


def subsets_max(arr):
    out = arr[:]
    for i in range(len(arr)):
        for j in bits(i):
            out[i] = max(out[i],out[i^(1<<j)])
    return out


def product_data(q):
    mu = products([1-t for t in q],q)
    nu = products([1]*len(q),[4*t*(1-t) for t in q])
    return mu,nu


def delete_bit(x,i):
    return (x & ((1<<i)-1)) | ((x>>(i+1))<<i)


def insert_zero(x,i):
    return (x & ((1<<i)-1)) | ((x>>i)<<(i+1))


def difference(f,i):
    return [Q(f[x]-f[x|(1<<i)],2) for x in range(len(f)) if not x&(1<<i)]


def restricted(f,law):
    idx = [i for i,t in enumerate(law) if 0<t<1]
    fixed = sum(1<<i for i,t in enumerate(law) if t==1)
    return ([f[fixed+sum(1<<idx[j] for j in bits(x))] for x in range(1<<len(idx))],
            [law[i] for i in idx])


def deterministic_and_composition_tests():
    laws = [[Q(0),Q(1),Q(0)],[Q(1),Q(1,2**82),Q(0)],[Q(1),HALF,Q(1,7)]]
    for mask in range(256):
        table = [char(mask,1<<x) for x in range(8)]
        for law in laws:
            f,q = restricted(table,law)
            data = profile(f,q)
            orig_mu = products([1-t for t in law],law)
            assert sum(a*t for a,t in zip(table,orig_mu))==data[2][0]
            assert sum(data[4])==sum(energy(table,orig_mu,law))
    for law in ([Q(0),Q(1),Q(1,2**143),Q(1,17),1-HALF,1-Q(1,13)],
                [Q(1),Q(1),Q(0),Q(0),HALF,Q(5,9)]):
        for trial in range(12):
            gs = [[rng.choice([-1,1]) for _ in range(4)] for j in range(3)]
            gs[trial%3] = [(-1)**trial]*4
            kids = [restricted(g,law[2*j:2*j+2]) for j,g in enumerate(gs)]
            child = [profile(g,q) for g,q in kids]
            outer = [rng.choice([-1,1]) for _ in range(8)]
            cut,outerq = restricted(outer,[(1-p[2][0])/2 for p in child])
            active = [p for p in child if p[3][0]!=1]
            _,nv,_,op,oi,oh = profile(cut,outerq)
            F,Fq = restricted(compose(outer,gs),law)
            _,_,_,fp,fi,fh = profile(F,Fq)
            weights = [a/nv[1<<i] for i,a in enumerate(oi)]
            delta = lambda p:sum(p[4])-1+p[3][0]
            assert fp[0]==op[0]
            assert sum(fi)-1+fp[0] == sum(oi)-1+op[0]+sum(w*delta(p) for w,p in zip(weights,active))
            c = [oh[t]+sum(w*p[5][t] for p,w in zip(active,weights)) for t in (0,1)]
            assert fh[0]<=c[1] and c[0]<=fh[1]
    print("   768 deterministic restrictions and 24 constant-child substitutions passed")


def mixed_differences(f,q,mu,nu,u,P):
    # Direct alternating sums, independently of the rational butterflies.
    M = superset_sum(P)
    for S in range(len(f)):
        a = b = Q(0)
        base = prod(1-q[j] for j in bits(S))
        signs = [(y,(-1)**y.bit_count()) for y in subs(S)]
        for x in subs((len(f)-1)^S):
            d = Q(sum(s*f[x|y] for y,s in signs),1<<S.bit_count())
            assert abs(d)<=1
            a += mu[x]*d
            b += mu[x]*d*d
        assert a==u[S]*base and b*nu[S]==M[S]*base


def fourth_test(f,q,eps=Q(1)):
    mu,nu = product_data(q)
    u = normalized(f,q)
    p = [a*a*b for a,b in zip(u,nu)]
    b,K = 3+eps,4+8/eps
    vals = superset_sum([z*b**B.bit_count() for B,z in enumerate(p)])
    lhs = sum(x**4*t for t,x in zip(mu,f))
    rhs = sum((K/b**2)**U.bit_count()*z*z/nu[U] for U,z in enumerate(vals))
    assert lhs<=rhs
    # Test the diagonal form from (Q) for an unrelated product reference.
    beta = [Q(1+j,2+len(q)) for j in range(len(q))]
    ref = products([1-x for x in beta],beta)
    diag = products([1]*len(q),[b*b+K*x/nu[1<<j] for j,x in enumerate(beta)])
    assert rhs<=sum(d*t*t/r for d,t,r in zip(diag,p,ref))


def analytic_column(f,q,weights):
    # An arbitrary positive family, including columns smaller than 1.
    mu,nu = product_data(q)
    U = normalized(f,q)
    P = [u*u*v for u,v in zip(U,nu)]
    N = sum(P)
    if not N:
        return
    M = sum(w*abs(a) for w,a in zip(mu,f))
    def columns(x):
        c = [2*(1-t if x>>j&1 else t) for j,t in enumerate(q)]
        return sum(a*b for a,b in zip(products([1]*len(q),c),weights))
    w = [columns(x) for x in range(len(mu))]
    assert min(w)>0
    assert (sum(a*b*abs(c) for a,b,c in zip(weights,nu,U))
            <=sum(t*z*abs(g) for t,z,g in zip(mu,w,f)))
    terms = [(Q(2)*N,M/N)]
    for p,u,b in zip(P,U,weights):
        if p:
            terms.append((2*p,abs(u)/b))
    terms += [(2*t*a*a,z) for a,t,z in zip(f,mu,w) if a]
    check_log_nonnegative(terms)


def column_certificate():
    # The coefficient of N and that of D are separately controlled.
    A=4*(exp_bounds(Q(1,4))[1]-1)
    B=32*(1-exp_bounds(Q(-3,32))[1])
    y=Q(3,2)
    assert B>A*y and 4*A*y/(B-A*y)<6 and A*B*y/((y-1)*(B-A*y))<Q(17,2)
    assert 4*Q(1,8)==HALF
    assert high_pivot_certificate(Q(1,4096),Q(21))==12
    b0=Q(1,1024)
    assert Q(2,4095)<b0
    cases=[]
    for m in (1,2):
        V=10 if m==1 else Q(25,2)*m*m
        gamma=54*m*m
        A=2*nhi(54)+4*(Q(17,2)+V+b0*(6+m+V))/gamma-2*b0*nlo(b0)
        B=Q(4,gamma)*(6+m+V)-2*nlo(1-b0)-NL
        cases.append(cut_certificate(A,B,Q(21),True))
    assert cases==[29,10]
    print("   independent column certificate 21 + 4 log2 m, rank intervals:",cases)


def smoothed_column(q,data,ranks,m):
    """Exact spectral norms, directed roots for the filtered derivative."""
    mu,nu,u,P,D,H=data
    n=len(q)
    pos=sorted(range(n),key=lambda j:ranks[j])
    p=[min(t,1-t) for t in q]
    V=Q(10) if m==1 else Q(25,2)*m*m
    gamma=54*m*m
    b0=Q(1,1024)
    for i in range(n):
        bit=1<<i
        J=D[i]-P[bit]
        if not J:
            continue
        masks=[S^bit for S in range(len(P)) if S&bit]
        v=nu[bit]
        pg={B:P[B|bit]/(v*(1+B.bit_count())) for B in masks}
        N=sum(pg.values())
        energy0=sum(B.bit_count()*x for B,x in pg.items())
        delta=v*energy0
        w=(N-pg[0])/energy0
        assert 0<w<=1 and J==delta*(1+w)
        assert v*N==P[bit]+delta*w
        low=high=mass=Q(0)
        sign=0
        for x,t in enumerate(mu):
            if x&bit:
                continue
            t=t/(1-q[i])
            s=T=Q(0)
            for j in pos:
                if i!=j:
                    z=int(((x>>j)&1)==int(q[j]<=HALF))
                    s+=(1-2*p[j])*(z-3*p[j])
                    T=max(T,s)
            # Direct physical expansion in centered monomials.
            al=au=Q(0)
            for B in masks:
                c=u[B|bit]*prod(2*(q[j]-((x>>j)&1)) for j in bits(B))
                a,b=root_bounds(Q(1,1+B.bit_count()),2,1<<768)
                if c<0:
                    a,b=b,a
                al+=c*a
                au+=c*b
            assert al<=au
            lower=Q(0) if al<=0<=au else min(abs(al),abs(au))
            upper=max(abs(al),abs(au))
            low+=t*T*lower**2
            high+=t*T*upper**2
            mass+=t*upper
            sign |= (1 if al<0 else 0)|(2 if au>0 else 0)
        if mass>D[i]/v:
            # One-sign derivatives have exact equality by their empty coefficient.
            assert sign in (1,2) and abs(u[bit])*v==D[i]
        assert high<=6*N+Q(17,2)*energy0
        RHS=2*N*nlo(D[i]/(v*N))+4*(V*energy0+low+(m+V)*N)/gamma
        lhs=Q(0)
        for B,t in pg.items():
            if not t:
                continue
            d=B.bit_count()
            weight=b0
            if d:
                weight=(1-b0)*w*(1-w)**(d-1)/gamma**d
                weight*=prod((1+ranks[j]/(10*(d+1)))**(-2) for j in bits(B))
            assert 0<weight<=1
            lhs+=t*nhi(nu[B]/t)
            RHS+=2*t*nlo(1/weight)
        assert lhs<=RHS


def maximal_column(q,order,mu,h,D,N,ranks,deep=False):
    """Pointwise columns and input-weighted maxima, old and new parameters."""
    n = len(q)
    p = [min(t,1-t) for t in q]
    pref = []
    for i in order:
        pref.append((pref[-1] if pref else 0)+p[i])
    old = new = Q(0)
    new_order = sorted(range(n),key=lambda j:ranks[j])
    rfac = [[(1+ranks[j]/(10*(d+1)))**(-2) for j in range(n)] for d in range(1,n+1)]
    if not n:
        return old,new
    sizes = list(range(1,n+1))
    for x,wt in enumerate(mu):
        z = [int(((x>>i)&1)==int(q[i]<=HALF)) for i in range(n)]
        def prefix(o,b):
            s = t = Q(0)
            for i in o:
                s += (1-2*p[i] if b==3 else 1)*(z[i]-b*p[i])
                t = max(t,s)
            return t
        T,U = prefix(order,16),prefix(new_order,3)
        old += wt*h[x]**2*T
        new += wt*h[x]**2*U
        for d in sizes:
            old_factors = [2*abs(z[j]-p[j])*min(1,(d/t)**2) for j,t in zip(order,pref)]
            new_factors = [2*t*abs(s-a) for s,a,t in zip(z,p,rfac[d-1])]
            assert sum(old_factors)<=2*T+68*d
            # This direct estimate uses the actual volume and works for any rank law.
            assert sum(new_factors)<=2*U+2*sum(4*a*(1-a)*t for a,t in zip(p,rfac[d-1]))
            if not deep:
                continue
            def elem(vals):
                poly = [Q(1)]+[Q(0)]*d
                for c in vals:
                    for j in range(d,0,-1):
                        poly[j] += c*poly[j-1]
                return poly[d]
            a,b = elem(old_factors),elem(new_factors)
            assert loghi(a)<=9*d+T/64
            assert nhi(b)<=d*nlo(54)+sum(new_factors)/54
    assert old <= 32*N+8*D
    A = 4*(exp_bounds(Q(1,4))[1]-1)
    B = 32*(1-exp_bounds(Q(-3,32))[1])
    y = Q(3,2)
    assert (B-A*y)*new<=A*(4*y*N+B*y*D/(y-1))
    assert new<=6*N+Q(17,2)*D
    return old,new


def check_remainder(f,q,data,J,orders,ranks,deep):
    mu,nu,u,P,ii,Hp = data
    n = len(q)
    ordered, pref = prefixes(q,orders)
    choices = []
    for i in range(n):
        a = u[1<<i]
        choices.append([0,int(2*a)] if abs(a)==HALF else [round(a)])
    for t,b in enumerate(product(*choices)):
        parity = (1-sum(b))%2
        y = [z-parity-sum(k*char(1<<i,x) for i,k in enumerate(b)) for x,z in enumerate(f)]
        assert all(z%2==0 for z in y)
        avg = sum(w*z for z,w in zip(y,mu))/2
        c0 = avg//1
        for c in ([c0,c0+1] if avg-c0==HALF else [round(avg)]):
            h = [z//2-c for z in y]
            U = normalized(h,q)
            ph = [v*a*a for a,v in zip(U,nu)]
            N = sum(z*z*w for z,w in zip(h,mu))
            Dv = energy(h,mu,q)
            D = sum(Dv,Q(0))
            assert abs(U[0])<=HALF and N==sum(ph) and N<=2*D
            assert abs(U[0])<=sum(w*abs(z) for w,z in zip(mu,h))<=N
            assert all(abs(z)<=1 for z in U)
            assert all(2*x<=z for x,z in zip(Dv,J))
            assert all(4*a<=b for a,b in zip(ph[1:],P[1:]))
            assert all(4*ph[S]==P[S] for S in range(len(ph)) if S.bit_count()>=2)
            E = bounds((p,nu[s]/p) for s,p in enumerate(ph) if p)
            R = bounds((p,pref[i]/s.bit_count()) for s,p in enumerate(ph) if s and p
                       for i in bits(s) if pref[i]>s.bit_count())
            assert E[0]>=0 and E[1]<=27*D+4*R[0] and Hp[1]<=2*LL*sum(J)+4*E[0]
            assert R[1]<=(8+3*loglo(len(orders)))*sum(J)/2
            if deep and t==0:
                old,_ = maximal_column(q,ordered,mu,h,D,N,ranks,deep=n<=5)
                assert E[1]<=20*D+4*R[0]+2*N+old/32
                refs = [Q(1, 7+((s+1)*29)%47) for s in range(len(h))]
                analytic_column(h,q,refs)
                analytic_column([Q(3*g-1,11) for g in h],q,[3*v+2 for v in refs])
                fourth_test(h,q)
    return len(list(product(*choices)))


def rank_intervals(q,orders):
    """Predecessor sign-variance ranks and the reciprocal-root combination."""
    n = len(q)
    v = [4*t*(1-t) for t in q]
    raw = [[] for _ in range(n)]
    for o in orders:
        assert sorted(o)==list(range(n))
        pos = Q(0)
        for i in o:
            raw[i].append(pos)
            pos += v[i]
    out = []
    for row in raw:
        if not min(row):
            out.append((Q(0),Q(0)))
        elif len(row)==1:
            out.append((row[0],row[0]))
        else:
            den = [root_bounds(1/t) for t in row]
            l,h = (sum(x[j] for x in den)**(-2) for j in (1,0))
            out.append((Q((l*UNIT)//1,UNIT),Q(-((-h*UNIT)//1),UNIT)))
    return raw,out


def rank_estimates(q,orders,raw,ranks,data):
    mu,nu,u,P,ii,Hp = data
    m = len(orders)
    n = len(q)
    for a in [Q(5,2),Q(10),Q(16)]:
        for k in range(1,n+2):
            assert (sum(nu[1<<i]*(1+x/(a*k))**(-2) for i,(x,_) in enumerate(ranks))
                    <= m+(1 if m==1 else Q(5,4))*a*m*m*k)
    for i in range(n):
        if not ii[i]:
            continue
        row = raw[i]
        t = abs(u[1<<i])
        rho = ii[i]/nu[1<<i]
        assert t<=rho<=sum(root_bounds(1/(1+x/2))[1] for x in row)
        a,b = ranks[i]
        assert a*rho*rho<=Q(32,27)
        if m==1:
            assert (1+a/2)*rho*rho<=1
        levels = [Q(0)]*(n+1)
        for S,p in enumerate(P):
            if S>>i&1:
                levels[S.bit_count()] += p
        for rate in [Q(1),HALF,Q(1,17),Q(1,1024)]:
            v = sum((1-rate)**(k-1)*levels[k] for k in range(1,n+1))
            assert v<=ii[i]*sum(root_bounds(1/(1+rate*x/2))[1] for x in row)
        j = sum(levels[2:])
        if not j:
            continue
        W = sum(p/k for k,p in enumerate(levels) if k>=2)
        assert W>0 and W<=j/2
        assert W*W*a<=4*Q(32,27)*j*j
        pay = sum((1-Q(1,k))*p*2*nhi(1+b/(10*k)) for k,p in enumerate(levels) if k>=2)
        rank_model_test(a,b,W,j,pay)
        assert (sum(p*nhi(1+b/(16*k)) for k,p in enumerate(levels) if k>=1)
                <=ii[i]*root_bounds(HALF)[0])
        # Exact strict-threshold tail, via the right limit at integral k.
        cum = Q(0)
        for k,p in enumerate(levels):
            cum += p
            assert a*cum*cum<=4*EL*k*ii[i]**2


def pair_and_derivative(f,q,data,deep=False):
    mu,nu,u,P,ii,Hp = data
    n = len(q)
    J = [a-P[1<<i] for i,a in enumerate(ii)]
    delta = sum(ii)-1+P[0]
    W = [sum(p/s.bit_count() for s,p in enumerate(P) if s>>i&1 and s.bit_count()>=2)
         for i in range(n)]
    assert sum(J)-sum(W)==delta and delta<=sum(J)<=2*delta
    assert sum(W)*sum(ii)<=(1-P[0])*sum(J)
    logterms = []
    for i in range(n):
        if not J[i]:
            continue
        v = nu[1<<i]
        a = abs(u[1<<i])
        rho = ii[i]/v
        assert v*(rho-a*a)==J[i]
        assert not a or P[1<<i]*min(nhi(v/P[1<<i]),1/a-a)<=2*J[i]
        t = [sum(p/s.bit_count() for s,p in enumerate(P) if s>>i&1 and s>>j&1 and i!=j)
             for j in range(n)]
        assert W[i]>0 and sum(t)==J[i]-W[i] and max(t)<=W[i]
        logterms += [(z,nu[1<<j]*W[i]/z) for j,z in enumerate(t) if z and nu[1<<j]*W[i]>z]
        if not deep:
            continue
        g = difference(f,i)
        law = q[:i]+q[i+1:]
        gm,gn = product_data(law)
        c = u[1<<i]
        assert sum(abs(x-c)*w for x,w in zip(g,gm))<=2*J[i]/v
        H = a**3+(1-a)**3
        if rho>a:
            z = (c**3)/H
            M43 = sum(w*root_bounds((x-z)**4,3)[1] for x,w in zip(g,gm))
            if M43**3*H>(J[i]/v)**3:
                # The slack vanishes at rho=u and at u=0. Near those faces
                # resolve the positive slack at a scale set by the exact law.
                guard = 4*(H.denominator.bit_length()+rho.denominator.bit_length()+BITS)
                M43 = sum(w*root_bounds((x-z)**4,3,1<<guard)[1] for x,w in zip(g,gm))
            assert M43**3*H<=(J[i]/v)**3
        fourth_test(g,law,Q(2,5))
        fair = all(t0==HALF for t0 in q)
        beta = [(1 if fair else Q(2,3))*z/W[i] for j,z in enumerate(t) if j!=i]
        refs = products([1-b for b in beta],beta)
        refs[0] = Q(0)
        U = normalized(g,law)
        Qsup = superset_sum(refs)
        cost = []
        for B,x in enumerate(U):
            S = insert_zero(B,i)|(1<<i)
            assert x==u[S]
            if not B or not x:
                continue
            k = S.bit_count()
            R = (9**B.bit_count()*Qsup[0] if fair else
                 sum(16**(B.bit_count()-V.bit_count())*12**V.bit_count()*Qsup[V]/gn[V]
                     for V in subs(B)))
            assert refs[B]>0 and R>0
            cost.append((P[S]/k,R*x*x*(J[i]/(k*W[i]))**3/(refs[B]*H)))
        check_log_nonnegative(cost)
    assert Hp[1]<=Q(25,2)*delta+bounds(logterms)[0]
    if all(t0==HALF for t0 in q):
        assert Hp[1]<=11*delta+bounds(logterms)[0]
    if delta:
        assert Hp[1]<=delta*(Q(25,2)+loglo(1+sum(W)*sum(nu[1<<i] for i in range(n))/delta))
    return J,delta


def removal_test(f,q,data,J):
    # Re-expand each of the two literal restrictions. Compute the entropy
    # loss by subtraction, without using the pointwise Taylor expression.
    mu,nu,u,P,D,H = data
    parent_delta = sum(D)-1+P[0]
    for i,t in enumerate(q):
        bit = 1<<i
        v = nu[bit]
        law = q[:i]+q[i+1:]
        prob,ref = product_data(law)
        child_delta = Q(0)
        costs = [(p,nu[S]/p) for S,p in enumerate(P) if S and p]
        for x,mass in ((0,1-t),(1,t)):
            g = [f[insert_zero(T,i)+x*bit] for T in range(len(ref))]
            coeff = normalized(g,law)
            powers = [z*z*a for z,a in zip(coeff,ref)]
            assert sum(powers)==1
            assert all(y==u[insert_zero(T,i)]+2*(t-x)*u[insert_zero(T,i)+bit]
                       for T,y in enumerate(coeff))
            child_delta += mass*(sum(energy(g,prob,law))-1+powers[0])
            costs.extend((-mass*p,ref[T]/p) for T,p in enumerate(powers) if T and p)
        assert parent_delta-child_delta==J[i]
        if not J[i]:
            assert log_identity(costs)
            continue
        rho = D[i]/v
        a = 1/(rho*(1-rho)) if rho<HALF else Q(4)
        assert (1-P[0]-D[i])*v<=J[i]*a
        s = 2 if rho==1 else -2*rho*nhi(rho)/(1-rho)
        ub = (s+3+2*nlo(Q(2,3)+root_bounds(a)[0]))*LL*J[i]
        drop = bounds(costs)[1]
        if drop > ub:
            drop = bounds(costs,guard=J[i].denominator.bit_length()+64)[1]
        # Refined bound (E'). Use the actual signed input bias and
        # subtract the loss as a single expression in binary logarithms.
        # Skewed ANDs make the gap quadratically small.
        m=abs(1-2*t)
        x=root_bounds(1/rho,unit=1<<(BITS+max(0,rho.denominator.bit_length())))[0]
        goal=[(-z,c) for z,c in costs]
        if rho<1:
            goal.append((-2*rho*J[i]/(1-rho),rho))
        else:
            goal.append((2*LL*J[i],2))
        for y,z in ((x+1,1+m),(x-1,1-m),(x+m,-2)):
            if y:
                goal.append((J[i]*z*y*y/(1-m*m),y))
        check_log_nonnegative(goal)
        assert drop<=ub
        if rho>=Q(1,104):
            assert drop<=Q(23,2)*J[i]
        if rho>=Q(1,32):
            assert drop<=Q(41,4)*J[i]


def reference_test(q,data,ranks,m,qblocks=1,counts=False):
    # Round the reference weights *up* and the target inclusion bounds
    # *down*. Verify all supersets and (D) directly for small sign cubes.
    mu,nu,u,P,D,H = data
    V,c,b,t,cut,target = gate_parameters(m,counts)
    M = qblocks*m*m
    K = 4+8/(b-3)
    vstar = b*b+K*t/(M*V)
    B0 = V*Q((UNIT*exp_bounds(t)[0])//1,UNIT)/t
    h = reference_h(c,t)[0]
    n = len(q)
    tvals = {}
    for d in range(1,n):
        def round_up(x):
            return Q(-((-x*UNIT)//1),UNIT)
        tvals[d] = [round_up((1+r/(10*(d+1)))**(-2)) for r in ranks]
        assert sum(nu[1<<j]*x for j,x in enumerate(tvals[d]))<=M*V*(d+c)
    for i in range(n):
        J = D[i]-P[1<<i]
        W = sum(p/S.bit_count() for S,p in enumerate(P) if S>>i&1 and S.bit_count()>=2)
        ref = [Q(0)]*len(P)
        for B in range(1,len(P)):
            if not (B>>i&1):
                d = B.bit_count()
                ref[B] = (nu[B]*prod(tvals[d][j] for j in bits(B))/
                          ((M*B0)**d*(d+c)**3))
        sup = superset_sum(ref)
        assert all(x<=h*nu[U]*(t/(M*V))**U.bit_count() for U,x in enumerate(sup))
        a = abs(u[1<<i])
        loss = a**3+(1-a)**3
        terms = []
        for B,y in enumerate(ref):
            if not y:
                continue
            d = B.bit_count()
            R = sum(b**(2*(d-U.bit_count()))*K**U.bit_count()*sup[U]/nu[U] for U in subs(B))
            assert 0<R<=h*vstar**d
            S=B+(1<<i)
            if P[S]:
                terms.append((P[S]/(d+1),R*u[S]**2*(J/((d+1)*W))**3/(y*loss)))
        check_log_nonnegative(terms)


def verify_gate(f,q,orders,deep=False):
    data = profile(f,q)
    mu,nu,u,P,ii,Hp = data
    raw,ranks = rank_intervals(q,orders)
    if deep:
        mixed_differences(f,q,mu,nu,u,P)
    J,delta = pair_and_derivative(f,q,data,deep)
    count = check_remainder(f,q,data,J,orders,[x for x,_ in ranks],deep)
    rank_estimates(q,orders,raw,ranks,data)
    m = len(orders)
    if deep:
        removal_test(f,q,data,J)
        if len(q)<=4 or (len(q)<=6 and m==1 and all(t==HALF for t in q)):
            reference_test(q,data,[x for x,_ in ranks],m)
            smoothed_column(q,data,[x for x,_ in ranks],m)
    C = Q(35,4) if m==1 else Q(57,5)+2*loglo(m)
    assert Hp[1]<=C*delta
    if all(t==HALF for t in q):
        _,I,H = uniform(f)
        assert H[1]<=(loglo(24+2*EL) if m==1 else C)*I
    return count



def kernel_rows(q,eta):
    # At mask x return the full conditional law after independent refresh.
    return [[(1-eta)*int(x>>i&1)+eta*t for i,t in enumerate(q)] for x in range(1<<len(q))]


def antichain_test():
    total = masks = 0
    for n in range(5):
        anti = []
        for mask in range(1<<(1<<n)):
            idx = list(bits(mask))
            if all(a&b not in (a,b) for a,b in combinations(idx,2)):
                anti.append(idx)
        assert len(anti)==[2,3,6,20,168][n]
        masks += len(anti)
        for q in [[HALF]*n,[Q(1,2**88),Q(2,7),Q(9,10),1-Q(1,2**127)][:n]]:
            mu,nu = product_data(q)
            for eta in [Q(1),HALF,Q(3,19),Q(1,2**40)]:
                rows = kernel_rows(q,eta)
                transition = []
                pv = sum(4*t*(1-t) for t in q)
                for x,law in enumerate(rows):
                    for i,t in enumerate(law):
                        assert min(t,1-t)>=eta*min(q[i],1-q[i])
                        assert t*(1-t)>=eta*q[i]*(1-q[i])
                    probs = products([1-t for t in law],law)
                    transition.append(probs)
                    assert sum(probs)==1
                    mass = [sum(w for a,w in enumerate(probs) if a.bit_count()==k)
                            for k in range(n+1)]
                    mx = max(mass)
                    v = sum((4*t*(1-t) for t in law),Q(0))
                    assert mx*mx*(1+v/2)<=1 and mx*mx*v<=Q(32,27)
                    assert all(mass[j]**2>=mass[j-1]*mass[j+1] for j in range(1,n))
                    for A in anti:
                        z = sum(probs[s] for s in A)
                        assert z<=mx and z*z*(1+eta*pv/2)<=1
                        assert z*z*2*sum(min(t,1-t) for t in law)<=1
                        total += 1
                for A in anti:
                    g = [0]*(1<<n)
                    for s in A:
                        g[s] = rng.choice([-1,1])
                    coeff = normalized(g,q)
                    P = [w*z*z for w,z in zip(nu,coeff)]
                    direct = sum(mu[x]*g[x]*transition[x][y]*g[y] for x in A for y in A)
                    noise = sum(w*(1-eta)**a.bit_count() for a,w in enumerate(P))
                    assert direct==noise and noise>=0
                    assert noise**2*(1+eta*pv/2)<=sum(P)**2
    print(f"   {masks} antichains through dimension 4, {total} conditional checks, signed refresh identities passed")


def regular_shape(f,order,negative=0):
    # Orientation mask complements the negative-weight bits.
    n = len(order)
    for i in order:
        bit = 1<<i
        prev = order[:order.index(i)]
        for x in range(1<<n):
            if x&bit:
                continue
            assert f[x^negative]>=f[(x|bit)^negative]
            for j in prev:
                if x>>j&1:
                    assert f[(x^bit^(1<<j))^negative]>=f[x^negative]
        # Check the antichain separately from the swap inequalities.
        before = sum(1<<j for j in prev)
        later = ((1<<n)-1) ^ before ^ bit
        for y in subs(later):
            piv = [z for z in subs(before) if f[(y|z)^negative]!=f[(y|z|bit)^negative]]
            assert all(a&b not in (a,b) for a,b in combinations(piv,2))


def gate_tests():
    rng.seed(184)
    checked = choices = 0
    for n in range(4):
        orders = [[(i+j)%n for j in range(n)] for i in range(n)] or [[]]
        for table in range(1<<(1<<n)):
            f = [char(table,1<<x) for x in range(1<<n)]
            for q in [[HALF]*n,[Q(1,2**143),Q(1,3),1-Q(1,2**72)][:n]]:
                choices += verify_gate(f,q,orders,True)
                checked += 1
    print(f"   {checked} exhaustive law/table pairs through n=3, {choices} linear roundings, restriction costs, smoothed columns and cubic references passed")
    n = 6
    count = 0
    for q in [[HALF]*n,[Q(1,2**(5+i*12)) for i in range(n)],
              [1-Q(1,2**(8+i*12)) if i%2 else Q(1,2**(7+i*13)) for i in range(n)]]:
        for weights,b in [([1]*n,n),([1]*n,2-n),([0]*n,1),([-2]+[0]*5,0),
                          ([6,1,1,1,1,1],1),([5,1,1,1,1,1],1),([5,-4,3,-2,1,-1],0)]:
            f = [1 if sum(a*char(1<<i,x) for i,a in enumerate(weights))>=b else -1
                 for x in range(1<<n)]
            order = sorted(range(n),key=lambda j:-abs(weights[j]))
            regular_shape(f,order,sum(1<<j for j,a in enumerate(weights) if a<0))
            verify_gate(f,q,[order],True)
            count += 1
        # A regular nonthreshold function. Winners 12, 3456 trade against losers 134, 256.
        for orient in (0,37):
            f = [1 if not ((x^orient)&3) or (x^orient).bit_count()<=2 else -1
                 for x in range(64)]
            regular_shape(f,list(range(6)),orient)
            verify_gate(f,q,[list(range(6))],True)
            count += 1
    for i in range(72):
        n = 3+i%6
        m = 1+(i//6)%4
        law = [HALF,Q(1,3),Q(1,64),Q(1,2**55),1-Q(1,2**91),Q(2,7),Q(9,10)]
        q = [rng.choice(law) for j in range(n)] if i%5 else [HALF]*n
        weights = [[rng.randrange(-9,10) for j in range(n)] for _ in range(m)]
        orders = [sorted(range(n),key=lambda j:-abs(w[j])) for w in weights]
        gates = []
        for w,order in zip(weights,orders):
            b = rng.randrange(-10,11)
            f = [1 if sum(a*char(1<<j,x) for j,a in enumerate(w))>=b else -1
                 for x in range(1<<n)]
            regular_shape(f,order,sum(1<<j for j,a in enumerate(w) if a<0))
            gates.append(f)
        outer = [rng.choice([-1,1]) for _ in range(1<<m)] if m>1 else [1,-1]
        f = [outer[sum(1<<j for j,g in enumerate(gates) if g[x]<0)] for x in range(1<<n)]
        verify_gate(f,q,orders,i%3==0)
    # Cases with a nontrivial rare-count maximum.
    q = [Q(1,64),Q(1,256),Q(1,2**41),Q(1,1024),Q(1,2**30)]
    for h in [[int(x==31) for x in range(32)],[x.bit_count()**3-3 for x in range(32)]]:
        mu,_ = product_data(q)
        d = sum(energy(h,mu,q))
        N = sum(t*t*w for t,w in zip(h,mu))
        assert min(maximal_column(q,list(range(5)),mu,h,d,N,[Q(i) for i in range(5)],True))>0
    print(f"   {count} extremal gates (including nonthreshold orders), 72 random combinations, rare-point maxima passed")


def orbit_transform(rows,t):
    """One coordinate at a time along interchangeable signs. U value per subset size."""
    vals = list(map(Q,rows))
    out = []
    while vals:
        n = len(vals)-1
        out.append(sum(comb(n,j)*t**j*(1-t)**(n-j)*x for j,x in enumerate(vals)))
        vals = [(x-y)/2 for x,y in zip(vals,vals[1:])]
    return out


def orbit_gates():
    # A threshold on n signs, increasing in the number of rare (negative) signs.
    cases = [(31,HALF,16),(129,HALF,65),(255,HALF,128),(144,Q(1,7),19),
             (80,Q(1,2**29),2),(48,Q(1,2**101),3),(56,Q(4,17),51)]
    for n,t,r in cases:
        vals = [1 if j>=r else -1 for j in range(n+1)]
        v = 4*t*(1-t)
        u = orbit_transform(vals,t)
        P = [comb(n,k)*v**k*a*a for k,a in enumerate(u)]
        ph = [comb(n,j)*t**j*(1-t)**(n-j) for j in range(n+1)]
        assert sum(P)==sum(ph)==1 and sum(a*b for a,b in zip(ph,vals))==u[0]
        rho = comb(n-1,r-1)*t**(r-1)*(1-t)**(n-r)
        assert abs(u[1])==rho
        I = sum(k*p for k,p in enumerate(P))
        delta = I-1+P[0]
        assert I==n*v*rho
        H = bounds((p,1/(u[k]**2)) for k,p in enumerate(P) if k and p)
        assert H[1]<=Q(35,4)*delta
        J = I-P[1]
        W = sum(P[2:])
        assert J-W==delta
        R = (n-1)*v
        # Last rank dominates every earlier rank at every size.
        for eta in (Q(1),HALF,Q(1,7),Q(1,63)):
            pgf = sum(p*k*(1-eta)**(k-1) for k,p in enumerate(P) if k)
            assert pgf*pgf*(1+R*eta/2)<=I*I
        x = Q(0)
        for k,p in enumerate(P):
            x += k*p
            assert x*x*R<=4*EL*k*I*I
        rank = sum(2*(k-1)*p*nhi(1+R/(10*k)) for k,p in enumerate(P) if k>=2)
        rank_model_test(R,R,W,J,rank)
        # Exact fourth moment from the derivative's orbit values, (Q) from inclusion counts.
        rhs = Q(0)
        for j in range(n):
            inner = sum(comb(n-1-j,k-j)*4**(k-j)*v**k*u[k+1]**2 for k in range(j,n))
            rhs += comb(n-1,j)*12**j/v**j*inner**2
        assert rho<=rhs
        if n<=56:
            # Exact distribution of the rare-prefix maximum for the symmetric integer remainder.
            b = round(u[1])
            parity = (1-n*b)%2
            rv = [(f-parity-b*(n-2*j))//2 for j,f in enumerate(vals)]
            c = round(sum(x*p for x,p in zip(rv,ph)))
            h = [z-c for z in rv]
            N = sum(p*y*y for p,y in zip(ph,h))
            D = n*v*(rho-2*b*u[1]+b*b)/4
            assert N<=2*D
            for drift in (3,16):
                states = Counter({(0,Q(0)):1})
                for k in range(1,n+1):
                    nxt = Counter()
                    for (cnt,mx),mult in states.items():
                        for z in [cnt,cnt+1]:
                            nxt[(z,max(mx,z-k*t*drift))] += mult
                    states = nxt
                assert sum(states.values())==1<<n
                et = sum(mult*ph[cnt]*h[cnt]**2*mx/comb(n,cnt) for (cnt,mx),mult in states.items())
                if drift==3:
                    et *= 1-2*t
                assert et <= (32*N+8*D if drift==16 else 36*D)
    print(f"   {len(cases)} exact threshold orbits through n=255, including p=2^-101 and prefix dynamic programming")



def large_mixed_test():
    # 80 symmetric fair inputs and 3 exceptional inputs. Use exact Walsh
    # sums by Hamming orbit on the fair bits, then rational biased butterflies.
    n = 80
    q = [Q(1,2**45), Q(19,20), Q(1,3)]
    p = [Q(1,2)]*n + q
    a, b = [18,9,1], [2,-3,14]
    orders = [sorted(range(n+3),key=lambda j:-abs(w[j])) for w in ([1]*n+a,[-1]*n+b)]
    _, pref = prefixes(p,orders)
    assert max(pref) > 32
    mu = products([1-t for t in q],q)
    nu = products([1]*3,[4*t*(1-t) for t in q])
    def sign(z):
        return 1 if z>=0 else -1
    def gate(j,x):
        return sign(n-2*j+sum(c*char(1 << i,x) for i,c in enumerate(a)))*sign(
            2*j-n+sum(c*char(1 << i,x) for i,c in enumerate(b)))
    f = [[gate(j,x) for x in range(8)] for j in range(n+1)]
    mass = []
    walsh_sq = [0]*8
    for k in range(n+1):
        poly = [0]*(n+1)
        for t in range(k+1):
            for u in range(n-k+1):
                poly[t+u] += (-1)**t*comb(k,t)*comb(n-k,u)
        w = [sum(a_i*f_i[x] for a_i,f_i in zip(poly,f)) for x in range(8)]
        for x,t in enumerate(w):
            walsh_sq[x] += t*t*comb(n,k)
        U = normalized([Q(t,1 << n) for t in w],q)
        mass.append([c*c*v for c,v in zip(U,nu)])
    assert walsh_sq == [1 << (2*n)]*8
    assert sum(comb(n,k)*sum(row) for k,row in enumerate(mass)) == 1
    Hp = bounds((comb(n,k)*v,nu[s]/v) for k,row in enumerate(mass)
                for s,v in enumerate(row) if v and (k or s))
    direct = [sum(Q(comb(n-1,j),1 << (n-1))*mu[x] for x in range(8)
                  for j in range(n) if f[j][x] != f[j+1][x])]*n
    special = [energy(row,mu,q) for row in f]
    direct += [sum(Q(comb(n,j),1 << n)*special[j][i] for j in range(n+1)) for i in range(3)]
    assert Hp[1] <= Q(67,5)*(sum(direct)-1+mass[0][0])
    for i,r in enumerate(pref):
        levels = [Q(0)]*(n+4)
        for k,row in enumerate(mass):
            for s,v in enumerate(row):
                count = comb(n-1,k-1) if i<n and k else 0
                if i>=n and s & (1 << (i-n)):
                    count = comb(n,k)
                levels[k+s.bit_count()] += count*v
        assert sum(levels) == direct[i]
        if r>=32:
            vv = 4*p[i]*(1-p[i])
            assert 2*direct[i] <= vv
            for k in range(1,len(levels)):
                assert sum(levels[:k+1])**2*r <= 8*8*k*direct[i]**2
    print("   83-bit product of two overlapping thresholds: exact biased spectrum and tails passed")


def obstruction_test():
    for w in (3,4,8,12):
        b = 1 << w
        W,I,H = uniform([1]+[-1]*(b-1))
        v = 1-Q(W[0]**2,b*b)
        assert v == Q(4,b)*(1-Q(1,b))
        assert set(W[1:]) == {2} and I*b == 2*w
        # The large product spectrum is the tensor power of this exact block.
        assert (Q(W[0]**2,b*b)+(b-1)*Q(4,b*b))**b == 1
        assert b*v*(1-v)**(b-1) > Q(1,20)
        assert Q(b*w,2)*Q(1,b)*Q(b//2,b-1) >= Q(w,4)
        assert H[1] <= loglo(24+2*EL)*I
    print("   four exact parity-of-AND tensor obstructions passed")


def conditional(vals,q,keep):
    out = list(map(Q,vals))
    for j,t in enumerate(q):
        if keep>>j&1:
            continue
        bit = 1<<j
        for x in range(len(vals)):
            if not x&bit:
                out[x]=out[x|bit]=(1-t)*out[x]+t*out[x|bit]
    return out


def put_mass(dist,key,value):
    if value:
        dist[key] = dist.get(key,Q(0))+value


def exact_emission_law(scopes,root,local,read):
    """Sum the whole randomized reference, independent of the witness construction."""
    N = len(scopes)
    emit = []
    for i,sp in enumerate(scopes):
        choices = [{},{}]
        for tag,w in root[i].items():
            for S,p in local[i].items():
                put_mass(choices[int(tag is not None)],(tag or 0)|S,w*p)
        tagmass = [sum(w.values()) for w in choices]
        emit.append(({s:z/tagmass[0] for s,z in choices[0].items()},
                     {s:z/tagmass[1] for s,z in choices[1].items()},tagmass))
    law = {}
    for tags in range(1<<N):
        initial = prod(e[2][tags>>i&1] for i,e in enumerate(emit))
        cur = {(tags,0,0):initial} if initial else {}
        for step in range(N+1):
            after = {}
            for (known,done,T),px in cur.items():
                queue = known^done
                if not queue:
                    put_mass(law,T,px)
                    continue
                i = next(bits(queue))
                for S,pi in emit[i][tags>>i&1].items():
                    more = {known:pi*px}
                    for j,sp in enumerate(scopes):
                        if known>>j&1 or not S&sp:
                            continue
                        no = Q(read,read+1)**((sp&S).bit_count())
                        more = {k|m:p*q for k,p in more.items() for m,q in ((0,no),(1<<j,1-no))}
                    for k,p in more.items():
                        put_mass(after,(k,done|(1<<i),S|T),p)
            cur = after
            if not cur:
                break
        assert not cur
    assert sum(law.values())==1
    return law


def overlap_case(q,scopes,gates,ordlists,kind,full):
    n,N = len(q),len(scopes)
    space = 1<<n
    axes = range(n)
    labels = range(N)
    m = max(map(len,ordlists))
    I = [[j for j,R in enumerate(scopes) if R>>i&1] for i in axes]
    r = max(map(len,I))
    islist = isinstance(kind,tuple)
    xor = kind=='xor'
    h = r*2**(r-1) if xor else 1
    if kind=='union':
        f = [max(col) for col in zip(*gates)]
    elif xor:
        f = [prod(col) for col in zip(*gates)]
    elif islist:
        d0,payoff = kind
        f = [payoff[sum(1<<l for l in [j for j,y in enumerate(col) if y>0][:d0])]
             for col in zip(*gates)]
    else:
        f = [kind[sum(1<<j for j,y in enumerate(col) if y<0)] for col in zip(*gates)]
    mu,nu,u,P,D,Hp = profile(f,q)
    W = 1-P[0]-sum(P[1<<i] for i in axes)
    J = W+sum(D)-1+P[0]
    if not J:
        assert Hp==(0,0)
        return 0
    E,V,pi,best = [],[],[],[]
    R = []
    for l,A in enumerate(scopes):
        ranks = [None]*n
        for order in ordlists[l]:
            assert set(bits(A))==set(order)
            acc = Q(0)
            for i in order:
                ranks[i] = acc if ranks[i] is None else min(ranks[i],acc)
                acc += nu[1<<i]
        R.append(ranks)
        if xor:
            y = conditional(f,q,space-1-A)
            a = conditional([(1-z*x)/2 for z,x in zip(y,f)],q,A)
        else:
            a = [Q(1+z,2) for z in gates[l]]
        assert all(0<=z<=1 for z in a)
        e = normalized(a,q)
        assert all(not z or not (s&~A) for s,z in enumerate(e))
        E.append(e)
        pi.append(e[0])
        V.append(subsets_max(list(map(abs,e))))
        best.append({S:max(subs(S),key=lambda T:abs(e[T])) for S in subs(A)})
        if xor:
            assert e[0]<=sum(D[i] for i in bits(A))/2
    lam = max(Q(1),sum(pi)*W/(r*J))
    if kind=='union':
        assert sum(pi)*Q(1-u[0],2)<=r*sum(D)/4
    if xor or kind=='union':
        assert lam==1
    if islist:
        lam = Q(32*(r+d0-1))
        assert sum(pi)<=r*lam  # every t>=1 keeps every label in these small trials

    G,owner = {},{}
    for i in axes:
        for S in range(space):
            if not S>>i&1 or not P[S]:
                continue
            candidates = []
            for l in I[i]:
                A = S & scopes[l]
                k = A.bit_count()
                if not V[l][A]:
                    continue
                a = R[l][i]/(240*r*r*m*m*h*h*k)
                b = 1/(h*r**3*40**k*V[l][A])
                candidates.append((max(Q(1),a**3,b**2),l))
            G[i,S],owner[i,S] = min(candidates)  # first entry is 2^(6 G_i)
        j = D[i]-P[1<<i]
        if not D[i]:
            continue
        bit = 1<<i
        df = [Q(f[x & ~bit]-f[x|bit],2) for x in range(space)]
        z = [int(bool(t)) for t in df]
        change = [[int(g[x]!=g[x^bit]) for x in range(space)] for g in gates]
        pieces = [[Q(0)]*space for l in labels]
        if xor:
            assert all(z[x]==sum(a[x] for a in change)%2 for x in range(space))
            incident = sum(1<<l for l in I[i])
            retain = {}
            for subset in subs(incident):
                keep = space-1-bit
                for l in bits(subset):
                    keep &= scopes[l]
                retain[subset] = keep
            # Verify the simultaneous hybrid witness on every pair of settings.
            for x in range(space):
                if not z[x] or x&bit:
                    continue
                for y in range(space):
                    if y&bit:
                        continue
                    good = good_l = 0
                    for subset,keep in retain.items():
                        a = (x&keep)|(y&~keep)
                        if z[a]:
                            good |= subset
                        for l in bits(subset):
                            if change[l][a]:
                                good_l |= 1<<l
                    assert good&good_l
            hints = []
            for l in I[i]:
                H = [A for B,A in retain.items() if B>>l&1]
                nums = [list(map(sum,zip(*(conditional(row,q,A) for A in H))))
                        for row in (z,change[l])]
                hints.append((l,nums))
            for x,g in enumerate(df):
                if g:
                    which = next(l for l,(a,b) in hints if r*min(a[x],b[x])>=1)
                    pieces[which][x] = g
        else:
            for x,g in enumerate(df):
                if g:
                    pieces[next(l for l in I[i] if change[l][x])][x]=g
        assert list(map(sum,zip(*pieces)))==df
        if islist:
            for l,gl in enumerate(pieces):
                for x,y in enumerate(gl):
                    if y:
                        assert sum(a[x]==1 for a in gates[:l])<d0
                rho_l = sum(t*y*y for t,y in zip(mu,gl))
                if not rho_l:
                    continue
                co = normalized(gl,q)
                for Dlabels in range(1<<l):
                    U = 0
                    for a in bits(Dlabels):
                        U |= scopes[a]
                    empty = sum(v*c*c for B,(c,v) in enumerate(zip(co,nu)) if not B&U)
                    event = sum(mu[x] for x in range(space)
                                if sum(gates[a][x]==1 for a in bits(Dlabels))<d0)
                    assert empty<=rho_l*event
                    assert event**r<=2**(d0-1)*prod(1-pi[a]/2 for a in bits(Dlabels))

        dom = [Q(0)]*space
        for l in I[i]:
            gl = pieces[l]
            if not any(gl):
                continue
            A = scopes[l]^bit
            glhat = normalized(gl,q)
            pg = [a*a*b for a,b in zip(glhat,nu)]
            rho = sum(pg)
            dom = [a+b/rho for a,b in zip(dom,pg)]
            outside = (space-1)^scopes[l]
            # Test (O1) on every outside slice via direct alternating differences.
            for w in subs(outside):
                for U in subs(A):
                    energy0 = Q(0)
                    for x in subs(A^U):
                        d = sum((-1)**t.bit_count()*gl[w|x|t] for t in subs(U))/(1<<U.bit_count())
                        prob = prod(q[j] if x>>j&1 else 1-q[j] for j in bits(A^U))
                        energy0 += prob*d*d
                    assert energy0<=4*h*2**U.bit_count()*V[l][U|bit]
            for eta in [Q(1),HALF,Q(1,11)]:
                pgf = sum(z*(1-eta)**((s&A).bit_count()) for s,z in enumerate(pg))
                assert pgf*pgf*eta*R[l][i]<=2*(h*m*rho)**2
            # Check the exponential rarity moment before taking its tail.
            moment = Q(0)
            for T,p in enumerate(pg):
                if p:
                    B = T&A
                    x = 4*h*40**B.bit_count()*V[l][B|bit]
                    moment += p*root_bounds(1/x,3)[1]
            assert moment<=rho
        assert all(p/D[i]<=dom[S^bit] for S,p in enumerate(P) if S&bit)
        if j:
            terms = [(p/6,G[i,S]) for S,p in enumerate(P) if p and S&bit and S!=bit]
            assert bounds(terms)[1]<=Q(17,25)*LL*j
            for cut in {g for _,g in terms if g>1}:
                prob = sum(6*p for p,g in terms if g>=cut)
                assert prob**6*cut<=(Q(17,25)*j)**6
    roots,locals_ = [],[]
    for l,A in enumerate(scopes):
        tag = {U:nu[U]*E[l][U]**2/(r*lam+pi[l]) for U in subs(A) if E[l][U]}
        tag[None] = 1-sum(tag.values())
        assert tag[None]>=r*lam/(r*lam+pi[l])
        loc = {}
        for B in subs(A):
            if B:
                s = B.bit_count()
                scale = 240*r*r*m*m*h*h*s
                loc[B] = nu[B]*prod(min(Q(1),(scale/R[l][i])**2) if R[l][i] else Q(1)
                                  for i in bits(B))/(4096*r*r*m**3*h*h)**s
        loc[0] = 1-sum(loc.values())
        assert loc[0]>=HALF
        for T in subs(A):
            if T:
                assert sum(p for B,p in loc.items() if B&T==T)<=nu[T]
                assert sum(p for U,p in tag.items() if U is not None and U&T==T)<=nu[T]
        roots.append(tag)
        locals_.append(loc)
    if full:
        Qlaw = exact_emission_law(scopes,roots,locals_,r)
        upp = superset_sum([Qlaw.get(S,Q(0)) for S in range(space)])
        assert all(p<=(2*r)**S.bit_count()*nu[S] for S,p in enumerate(upp))
    lamcharge = sum(loglo(1+t/(r*lam)) for t in pi)
    C = 13+LL+2*LL/EU+2*loglo(40)+11*loglo(r)+3*loglo(m)+4*loglo(h)+loglo(lam)
    seen = 0
    for S,p in enumerate(P):
        if not p or S.bit_count()<2:
            continue
        owned = [sum(1<<i for i in bits(S) if owner[i,S]==l) for l in labels]
        used = {l for l in labels if owned[l]}
        def closure(active,emissions):
            while True:
                out = active | {v for v in used if any(emissions[u]&scopes[v] for u in active)}
                if out==active:
                    return out
                active = out
        reach = {l:closure({l},owned) for l in used}
        tags = {l for l in used if all(l not in reach[j] or (j in reach[l] and j>=l) for j in used)}
        assert closure(tags,owned)==used
        U = [best[l][S&scopes[l]] if l in tags else 0 for l in labels]
        assert all(not (scopes[a]&scopes[b]&S) for a,b in combinations(tags,2))
        emitted = [t|(z&~sum(U)) for z,t in zip(owned,U)]
        assert sum(emitted)==S and closure(tags,emitted)==used
        prob = prod(roots[l][U[l] if l in tags else None] for l in labels)
        prob *= prod(locals_[l][owned[l]&~sum(U)] for l in used)
        marks = len(used)-len(tags)
        trials = sum(len(I[i]) for i in bits(S))
        prob *= Q(r,r+1)**trials/r**marks
        if full:
            assert Qlaw[S]>=prob
        cost = lamcharge+S.bit_count()*C+sum(Q(5,3)*loglo(G[i,S]) for i in bits(S))
        assert prob>0 and loghi(nu[S]/prob)<=cost
        seen += 1
    assert Hp[1]<=(88+24*loglo(r)+6*loglo(m)+8*loglo(h)+2*loglo(lam))*(J-W)
    return seen


def overlap_tests():
    rng.seed(184)
    heavy = [Q(1,2**61),Q(1,5),1-Q(1,2**86),Q(2,7),HALF,Q(1,3)]
    cases = support = fullcount = 0
    for it in range(9):
        n = 4 if it<3 else 5 if it<6 else 6
        scopes = ([7,14] if n==4 else [7,14,25] if n==5 else [15,28,51,42])
        q = ([HALF]*n if it%3==0 else heavy[:n] if it%3==1 else
             [Q(1,2**(11+5*i)) for i in range(n)])
        gates,orders = [],[]
        for l,A in enumerate(scopes):
            bits0 = list(bits(A))
            tests = []
            os = []
            for j in range(1+int(it%3==1)):
                w = {i:rng.choice([-3,-2,-1,1,2,3]) for i in bits0}
                if it%3==2:
                    w = {i:-1 for i in bits0}
                b = len(bits0) if it%3==2 else rng.choice([0,1])
                tests.append([1 if sum(t*char(1<<i,x) for i,t in w.items())>=b else -1
                              for x in range(1<<n)])
                os.append(sorted(bits0,key=lambda i:-abs(w[i])))
            gates.append([prod(col) for col in zip(*tests)])
            orders.append(os)
        if it in (0,3):
            # Two nearly identical local functions, with a large shared part that cancels.
            gates[0] = [1 if (x&6)==6 or (x&3)==3 else -1 for x in range(1<<n)]
            gates[1] = [1 if (x&6)==6 or (x&10)==10 else -1 for x in range(1<<n)]
            orders[0],orders[1]=[[1,2,0]],[[1,2,3]]
        outer = [1]+[rng.choice([-1,1]) for _ in range((1<<len(scopes))-2)]+[-1]
        answers = [(-1)**(z.bit_length()+z.bit_count()) for z in range(len(outer))]
        for kind in ('union','xor',outer,(1,answers),(2,outer)):
            full = it<6 and (not isinstance(kind,tuple) or it<3)
            count = overlap_case(q,scopes,gates,orders,kind,full)
            if count:
                cases += 1
                support += count
                fullcount += int(full)
    assert cases>=30 and fullcount>=17 and support>=400
    print(f"   {cases} overlap gates, {support} forest witnesses, {fullcount} full emission laws passed")



def nested_law(n,scope,path,children,tags,local,r):
    # Dynamic programming over the random process, independent of any
    # witness order. All prefix draws retain every child in these trials.
    h = len(scope)
    operations = []
    for u,sons in enumerate(children):
        if not sons:
            operations.append({(0,B):p for B,p in local[u].items()})
            continue
        choices = {(0,0):Q(1)}
        for v in sons:
            out = {}
            for (hit,S),p in choices.items():
                for B,t in tags[v].items():
                    mark = (1<<v) if B is not None else 0
                    put_mass(out,(hit|mark,S|(B or 0)),p*t)
            choices = out
        assert sum(choices.values())==1
        operations.append(choices)
    up = [sum(1<<j for j in branch) for branch in path]
    @lru_cache(maxsize=None)
    def marks(active,bits0):
        out = {active:Q(1)}
        for v in range(1,h):
            if (active>>v)&1 or not (bits0&scope[v]):
                continue
            no = Q(r,r+1)**(bits0&scope[v]).bit_count()
            nxt = {}
            for a,x in out.items():
                put_mass(nxt,a,x*no)
                put_mass(nxt,a|up[v],x*(1-no))
            out = nxt
        return out
    @lru_cache(maxsize=None)
    def step(active,done,mask):
        if active==done:
            return {mask:Q(1)}
        i=next(bits(active^done))
        nxt={}
        for (reach,emit),p in operations[i].items():
            for a,t in marks(active|reach,emit&~mask).items():
                put_mass(nxt,(a,mask|emit),p*t)
        out={}
        for (a,V),p in nxt.items():
            for S,t in step(a,done|(1<<i),V).items():
                put_mass(out,S,p*t)
        return out
    law=step(1,0,0)
    assert sum(law.values())==1
    return [law.get(j,Q(0)) for j in range(1<<n)]


def nested_case(q,depth,trial,full=False):
    rnd = Random(95200+trial)
    n=len(q)
    space=1<<n
    scope,path,children,truth,orders=[],[],[],[],{}
    s=1+int(trial%3==2)
    # A binary nested list, including independent output negations at each node.
    def make(d,anc):
        v=len(scope)
        scope.append(0)
        path.append(anc+[v])
        children.append([])
        truth.append(None)
        if not d:
            js=rnd.sample(range(n),1+rnd.randrange(min(n,3)))
            scope[v]=sum(1<<j for j in js)
            weights={i:rnd.choice([-3,-1,1,3]) for i in js}
            orders[v]=sorted(js,key=lambda i:-abs(weights[i]))
            cut=rnd.choice([0,1,-1])
            truth[v]=[1 if sum(w*char(1<<j,x) for j,w in weights.items())>=cut else -1
                      for x in range(space)]
        else:
            a,b=(make(d-1,path[v]) for _ in range(2))
            children[v]=[a,b]
            scope[v]=scope[a]|scope[b]
            tab=([1,1,-1] if trial%3==0 else [1,-1,-1]) if s==1 else [1,-1,-1,1]
            orientation=1 if trial%3==0 else rnd.choice([-1,1])
            truth[v]=[orientation*tab[(0 if x>0 else 1 if y>0 else 2) if s==1
                                       else (x>0)+2*(y>0)]
                      for x,y in zip(truth[a],truth[b])]
        return v
    make(depth,[])
    leaves=list(orders)
    h=len(scope)
    r=max(sum(bool(scope[l]>>i&1) for l in leaves) for i in range(n))
    mu,nu,u,P,D,H=profile(truth[0],q)
    c=43+10*loglo(r)+2*loglo(depth+1)+depth*(53+18*loglo(r)+2*loglo(r+s-1))
    delta=sum(D)-1+P[0]
    assert H[1]<=c*delta
    J=delta+sum(p for S,p in enumerate(P) if S.bit_count()>=2)
    A0=32*r*r*(r+s-1)
    pi,bs,tags,local,ranks={},{},{},{},{}
    for v in range(1,h):
        e=normalized([Q(1+x,2) for x in truth[v]],q)
        pi[v]=e[0]
        bs[v]={S:max(subs(S),key=lambda T:abs(e[T])) for S in subs(scope[v])}
        tags[v]={U:nu[U]*e[U]**2/(A0+pi[v]) for U in subs(scope[v]) if e[U]}
        tags[v][None]=1-sum(tags[v].values())
        assert tags[v][None]==A0/(A0+pi[v])
        if v in leaves:
            rank=Q(0)
            for i in orders[v]:
                ranks[v,i]=rank
                rank+=nu[1<<i]
            assert rank<240*r*r
            b={B:nu[B]/(4096*r*r)**B.bit_count() for B in subs(scope[v]) if B}
            b[0]=1-sum(b.values())
            assert b[0]>=HALF
            local[v]=b
        for T in subs(scope[v]):
            if T:
                assert sum(p for B,p in tags[v].items() if B is not None and T&B==T)<=nu[T]
    assert all(r*sum(pi[v] for v in sons)<=A0 for sons in children)
    all_law=nested_law(n,scope,path,children,tags,local,r) if full else None
    if full:
        assert all(p<=nu[T]*((depth+1)*r)**T.bit_count() for T,p in enumerate(superset_sum(all_law)))
    # Exact signed pieces from following the first changed child.
    for i in range(n):
        mask=1<<i
        pieces={l:[Q(0)]*space for l in leaves if scope[l]&mask}
        for x in range(space):
            y=x^mask
            if truth[0][x]==truth[0][y]:
                continue
            v=0
            while children[v]:
                j=next(j for j,t in enumerate(children[v]) if truth[t][x]!=truth[t][y])
                assert sum(truth[t][x]>0 for t in children[v][:j])<s
                v=children[v][j]
            pieces[v][x]=Q(truth[0][x&~mask]-truth[0][x|mask],2)
        assert sum(t*z*z for row in pieces.values() for z,t in zip(row,mu))==D[i]/nu[mask]
        for l,row in pieces.items():
            if not any(row):
                continue
            pg=[a*a*v for a,v in zip(normalized(row,q),nu)]
            for v in path[l][1:]:
                # (O1) after averaging over the exterior, and the moment
                # of the rarity cost, for each ancestor, not just the leaf.
                e=normalized([Q(1+x,2) for x in truth[v]],q)
                moment=Q(0)
                for B,t in enumerate(pg):
                    if t:
                        R=(B|mask)&scope[v]
                        b=abs(e[bs[v][R]])
                        assert b>0
                        moment+=t*root_bounds(1/(4*40**(R.bit_count()-1)*b),3)[1]
                assert moment<=sum(pg)
    prices=[]
    witnesses=tries=skipped=0
    for S,p in enumerate(P):
        k=S.bit_count()
        if not p or k<2:
            continue
        owner={}
        total=Q(1)
        for i in bits(S):
            possible=[]
            for l in leaves:
                if not (scope[l]>>i&1):
                    continue
                cost=Q(1)
                for v in path[l][1:]:
                    R=S&scope[v]
                    T=bs[v][R]
                    if T not in tags[v]:
                        break
                    b2=tags[v][T]*(A0+pi[v])/nu[T]
                    cost*=max(1,1/(r**6*40**(2*R.bit_count())*b2))
                else:
                    possible.append((cost,l))
            # At equal costs use a deterministic coordinate-dependent ordering.
            val,l=min(possible,key=lambda z:(z[0],(z[1]+trial+i)%h))
            total*=val
            owner[i]=l
        prices.append((p,total))
        used=set().union(*(path[l] for l in owner.values()))
        A={v:sum(1<<i for i,l in owner.items() if v in path[l]) for v in used}
        counts=Counter()
        best=None
        for order in permutations(bits(S)):
            marked={}
            tag={}
            done={0}
            draws={}
            emitted=0
            for i in order:
                for v in path[owner[i]][1:]:
                    if v in done:
                        continue
                    done.add(v)
                    if scope[v]&emitted:
                        marked[v]=next(bits(scope[v]&emitted))
                    else:
                        tag[v]=bs[v][S&scope[v]]
                        assert tag[v] in tags[v] and not tag[v]&emitted
                        emitted |= tag[v]
                        counts[v]+=1
                    if v in leaves:
                        draws[v]=A[v]&~emitted
                        emitted |= draws[v]
                assert emitted>>i&1
            assert emitted==S and done==used
            assert sum(tag.values())+sum(draws.values())==S
            kt=sum((S&scope[v]).bit_count() for v in tag)
            if best is None or kt<best[0]:
                best=(kt,tag,marked,draws)
            tries+=1
        assert all(x*(S&scope[v]).bit_count()<=factorial(k)*A[v].bit_count() for v,x in counts.items())
        kt,tag,marked,draws=best
        assert kt<=k*depth
        # Independently close the reach relation in actual processing order.
        active={0}
        emitted=0
        while True:
            current=len(active)
            for v in list(active):
                if v in leaves:
                    emitted |= draws[v]
                for child in children[v]:
                    if child in tag:
                        active.add(child)
                        emitted |= tag[child]
            for v,i in marked.items():
                if emitted>>i&1:
                    active.update(path[v])
            if len(active)==current:
                break
        assert active==used and emitted==S
        price=Q(1)
        for v in used:
            if v in leaves:
                price*=local[v][draws[v]]
            else:
                price*=HALF*prod(tags[y][tag.get(y)] for y in children[v])
        trials=sum((scope[v]&S).bit_count() for v in range(1,h))
        price*=Q(r,r+1)**trials/r**len(marked)
        assert 0<price<=1
        if full:
            assert price<=all_law[S]
        base=(13+4*loglo(r)+2*LL/EU+depth*(2*(1+LL)+LL/32+5+9*loglo(r)
              +loglo(r+s-1)+2*loglo(40)+LL))
        assert loghi(nu[S]/price)<=k*base+loglo(total)
        witnesses+=1
        skipped+=len(marked)
    assert bounds(prices)[1]<=(1+3*depth)*LL*J
    return witnesses,tries,skipped


def nested_tests():
    W=T=S=0
    for t in range(36):
        n = 3 if t<9 else 4+t%2
        q = [HALF]*n if t%2 else [Q(1,2**91),1-Q(1,2**67),Q(1,5),HALF,Q(3,8)][:n]
        a,b,c=nested_case(q,2 if t<9 else 2+t%3,t,t<9)
        W+=a
        T+=b
        S+=c
    assert W>30 and T>100 and S>10
    print(f"   36 nested formulas, {W} witnesses, {T} planning orders, {S} shared-scope marks, 9 exact laws passed")


def martingale(paths,check=False):
    """Paths consist of (mass, values until stopping). Width excludes stopped paths."""
    assert sum(p for p,_ in paths)==1
    assert len({M[0] for _,M in paths})==1
    depth = max(len(M) for _,M in paths)-1
    moves = [(p,x,y-x) for p,M in paths for x,y in zip(M,M[1:])]
    E = sum(p*d*d for p,x,d in moves)
    N = sum(p*M[-1]**2 for p,M in paths)
    assert E==N-paths[0][1][0]**2
    if not E:
        return 0
    anchors = []
    width = 0
    for t in range(depth):
        alive = [(p,M) for p,M in paths if t+1<len(M)]
        width = max(width,len({M[t] for p,M in alive}))
        anchors.append(sum(p*M[t] for p,M in alive)/sum(p for p,M in alive))
        if check:
            mart = {}
            for p,M in alive:
                key = tuple(M[:t+1])
                mart[key] = mart.get(key,Q(0))+p*(M[t+1]-M[t])
            assert all(not a for a in mart.values())
    K = 2*nlo(36)+2+nlo(9)
    M1 = bounds((p*d*d,E/(d*d)) for p,x,d in moves if d and E>d*d)[1]*NU
    M2 = bounds((p*d*d,x*x/(d*d)) for p,x,d in moves if d and abs(x)>abs(d))[1]*NU
    assert M1<=K*width*E and M2<=(K*width+nlo(4)+2/EU)*E+2*N/EU
    if not check:
        return width
    variation = end = r2 = cost = disp = Q(0)
    tail = []
    segments = {}
    for p,M in paths:
        t = len(M)-1
        if not t:
            continue
        C = anchors[:t]+[anchors[t-1]]
        Z = [m-c for m,c in zip(M,C)]
        variation += p*sum(abs(a-b) for a,b in zip(C,C[1:]))
        end += p*abs(Z[-1])
        for z,a,b in zip(Z,M,M[1:]):
            tail.append((max(abs(z)/2,abs(a-b)),p*(a-b)**2))
        for mode,base in enumerate((Z,M)):
            j = 0
            while j<t:
                i = j
                r = abs(base[i])
                j += 1
                while j<t and base[i]*base[j]>0 and abs(base[j])<=2*r:
                    j += 1
                if mode==0:
                    r2 += p*min(E,r*r)
                    disp += p*(M[j]-M[i])**2
                    if r:
                        segments.setdefault(tuple(M[:i+1]),[]).append((p,M[i:j+1]))
                else:
                    cost += p*r*r
    assert variation**2<=9*E and end**2<=9*E and disp==E
    assert r2<=8*E and cost<=2*N+2*E
    mass = Q(0)
    for s,k in sorted(tail):
        mass += k
        assert mass*mass<=36**2*s*s*E
    for seg in segments.values():
        ps = sum(p for p,_ in seg)
        assert martingale([(p/ps,M) for p,M in seg])<width
    return width


def moment_entropy(vals,q,guard=0):
    mu,nu = product_data(q)
    U = normalized(vals,q)
    p = [a*a*v for a,v in zip(U,nu)]
    return (sum(p),sum(s.bit_count()*w for s,w in enumerate(p)),
            bounds(((w,nu[s]/w) for s,w in enumerate(p) if w),guard),
            bounds(((t*x*x,1/Q(x*x)) for t,x in zip(mu,vals) if x),guard))


def martingale_layers(vals,law,cuts):
    levels = [None]*len(cuts)
    levels[-1] = vals
    for j in reversed(range(len(cuts)-1)):
        a,b = cuts[j:j+2]
        mu = products([1-t for t in law[a:b]],law[a:b])
        levels[j] = [sum(w*levels[j+1][x+(y<<a)] for y,w in enumerate(mu)) for x in range(1<<a)]
    return levels


def program_test(g,q,cuts,w,deep):
    """Check all suffix martingales and reconstruct both sides of the entropy telescope."""
    n = len(q)
    levels = len(cuts)-1
    mu,nu = product_data(q)
    U = normalized(g,q)
    P = [x*x*z for x,z in zip(U,nu)]
    hit = [sum(bool(s & ((1<<b)-(1<<a))) for a,b in zip(cuts,cuts[1:])) for s in range(len(P))]
    Db = sum(k*p for k,p in zip(hit,P))
    N,D,H,phys = moment_entropy(g,q)
    assert H[1]<=phys[0]+13*(D-Db)+(17*w+13)*Db+(2*LL/EU)*N
    NN = DD = excess = Q(0)
    increase = [Q(0),Q(0)]
    count = 0
    for j,cut in enumerate(cuts):
        table = [normalized(g[x::1<<cut],q[cut:]) for x in range(1<<cut)]
        prefix = q[:cut]
        pm = products([1-t for t in prefix],prefix)
        for mask in range(1<<(n-cut)):
            if j<levels and not mask&((1<<(cuts[j+1]-cut))-1):
                continue
            Y = [row[mask] for row in table]
            S = mask<<cut
            if not any(Y):
                continue
            count += 1
            X = martingale_layers(Y,prefix,cuts[:j+1])
            paths = [(p,[v[x&((1<<cuts[t])-1)] for t,v in enumerate(X)]) for x,p in enumerate(pm)]
            assert martingale(paths,deep and (not mask or mask.bit_count()==1))<=w
            if not mask and deep:
                stopped = []
                stops = [{x for x in range(1<<k) if (x*7+t)%5==0} for t,k in enumerate(cuts)]
                for x,(p,v) in enumerate(paths):
                    idx = next((t for t,k in enumerate(cuts) if t and (x&((1<<k)-1)) in stops[t]),j)
                    stopped.append((p,v[:idx+1]))
                assert martingale(stopped,True)<=w
            tot = sum(p*v*v for p,v in zip(pm,Y))
            NN += nu[S]*tot
            DD += nu[S]*(tot-X[0][0]**2)
            assert X[0][0]==U[S]
            assert tot*nu[S]==sum(P[S+x] for x in range(1<<cut))
            for t in range(j):
                a,b = cuts[t:t+2]
                pa = products([1-x for x in q[:a]],q[:a])
                pb = products([1-x for x in q[a:b]],q[a:b])
                for x,wt in enumerate(pa):
                    y = X[t][x]
                    row = X[t+1][x::1<<a]
                    assert len(set(row))<=2
                    z,d,h,f = moment_entropy(row,q[a:b])
                    var = z-y*y
                    assert d>=var
                    if not var:
                        continue
                    costs = [(p*(v-y)**2,y*y/(v-y)**2) for p,v in zip(pb,row)
                             if v!=y and abs(y)>abs(v-y)]
                    inc = h[0]-f[1], h[1]-f[0]
                    upper = 13*(d-var)+(3*LL+4)*var+bounds(costs)[0]
                    if inc[1]>upper:  # resolve cancellation to relative precision in the variance
                        extra = (z/var).numerator.bit_length()-(z/var).denominator.bit_length()+4
                        _,_,h,f = moment_entropy(row,q[a:b],extra)
                        inc = h[0]-f[1], h[1]-f[0]
                    assert inc[1]<=upper
                    excess += nu[S]*wt*(d-var)
                    for e in range(2):
                        increase[e] += nu[S]*wt*inc[e]
    assert DD==Db and NN==N+Db and excess==D-Db
    assert H[0]-phys[1]<=increase[1] and increase[0]<=H[1]-phys[0]
    assert increase[1]-increase[0]<Q(1,10**33)*max(1,N)
    if all(abs(x)==1 for x in g):
        delta = D-1+P[0]
        db = Db-1+P[0]
        assert 0<=db<=delta
        Hp = bounds((p,nu[s]/p) for s,p in enumerate(P) if s and p)
        assert Hp[1]<=(17*w+30)*delta
        # Check the final grouping and affine rounding independently.
        nb = dd = dbb = last = only = Q(0)
        mean = [None]+[U[1<<i] for i in range(n)]
        for j,(a,b) in enumerate(zip(cuts,cuts[1:])):
            for mask in range(1,1<<(b-a)):
                S = mask<<a
                offset = round(mean[S.bit_length()]) if S.bit_count()==1 else 0
                for T in range(1<<a):
                    z = nu[T|S]*(U[T|S]-(offset if not T else 0))**2
                    nb += z
                    dd += z*T.bit_count()
                    dbb += z*hit[T]
                    last += z*(mask.bit_count()-1)
                    if not T and offset:
                        only += z
        assert nb<=3*delta and dd+last==delta and dbb==db and only<=nb
    return count


def modular_program(n,q0):
    # Ordered width-3 program with common bias. Orbit suffix coefficients by mixed differences.
    val = [Q(1),Q(-1),Q(-1)]
    law = [q0]*n
    v = 4*q0*(1-q0)
    u = orbit_transform([val[j%3] for j in range(n+1)],q0)
    P = [comb(n,k)*v**k*a*a for k,a in enumerate(u)]
    assert sum(P)==1
    delta = sum((k-1)*p for k,p in enumerate(P) if k)
    H = bounds((p,1/(u[k]**2)) for k,p in enumerate(P) if k and p)
    assert H[1]<=81*delta
    probs = [[Q(1),Q(0),Q(0)]]
    for j in range(n):
        p = probs[-1]
        probs.append([(1-q0)*p[i]+q0*p[i-1] for i in range(3)])
    # For the root and a range of suffix sizes, propagate the three conditional means.
    for k in sorted({0,1,3,n//2,n-1}):
        f = val
        for _ in range(k):
            f = [(f[i]-f[(i+1)%3])/2 for i in range(3)]
        N = sum(p*x*x for p,x in zip(probs[n-k],f))
        jumps = []
        for j in reversed(range(n-k)):
            avg = [(1-q0)*f[i]+q0*f[(i+1)%3] for i in range(3)]
            jumps += [(p*t,avg[i],f[(i+b)%3]-avg[i]) for i,p in enumerate(probs[j])
                      for b,t in enumerate([1-q0,q0])]
            f = avg
        assert f[0]==u[k]
        E = sum(p*d*d for p,y,d in jumps)
        assert E==N-u[k]**2
        e1 = bounds((p*d*d,E/(d*d)) for p,y,d in jumps if d and E>d*d)
        e2 = bounds((p*d*d,y*y/(d*d)) for p,y,d in jumps if d and y*y>d*d)
        assert e1[1]<=51*E and e2[1]<=55*E+2*N


def program_tests():
    rng.seed(410184)
    counts = cases = 0
    for trial in range(20):
        w = 2+trial%3
        sizes = ([1]*6 if trial%4==0 else [1,2,2,1] if trial%4==1 else
                 [2,3,2] if trial%4==2 else [2,1,2,1,2])
        cuts = [0]+[sum(sizes[:k+1]) for k in range(len(sizes))]
        n = cuts[-1]
        q = ([HALF]*n if trial%3==0 else
             [rng.choice([Q(1,2**47),HALF,Q(1,11),Q(9,10),1-Q(1,2**69)]) for _ in range(n)])
        state = [0]*(1<<n)
        for a,b in zip(cuts,cuts[1:]):
            maps = []
            for s in range(w):
                weights = [rng.choice([-3,-1,1,2]) for _ in range(b-a)]
                signs = [sum(t*char(1<<i,x) for i,t in enumerate(weights))>=0 for x in range(1<<(b-a))]
                targets = [s,(s+1+rng.randrange(w-1))%w]
                maps.append([targets[x] for x in signs])
            state = [maps[s][(x>>a)&((1<<(b-a))-1)] for x,s in enumerate(state)]
        targets = [1 if i%2 else -1 for i in range(w)]
        if trial%2:
            targets = [Q(z)+Q(1,2**(5+i)) for i,z in enumerate(targets)]
        f = [targets[s] for s in state]
        counts += program_test(f,q,cuts,w,trial%3==0)
        cases += 1
    for n,t in ((97,HALF),(80,Q(1,17)),(64,Q(1,2**53))):
        modular_program(n,t)
    print(f"   {cases} state-dependent programs, {counts} suffixes, stopped martingales and 3 wide-input orbits passed")

def ag_core():
    def line(c, d):
        return sum(1 << j for j in range(9)
                   if (j//3 if d is None else j%3-d*(j//3)) % 3 == c)
    aa = [line(c, d) for d in (None, 0) for c in range(3)]
    bb = [line(c, d) for d in (1, 2) for c in range(3)]
    assert all((u & v).bit_count() == 1 for u in aa for v in bb)
    L = [int(any((x & a) == 0 for a in aa))-int(any((x & b) == b for b in bb))
         for x in range(512)]
    assert Counter(L) == {1:247, -1:247, 0:18}
    host = {}
    cols = []
    for i in range(9):
        u = 511 ^ sum(1 << j for j in range(9) if i//3 != j//3 and i%3 != j%3)
        v = u ^ (1 << i)
        assert u > v and L[u] == L[v] == 0
        host[u] = host[v] = i
        for x in (u, v):
            other = [L[x ^ (1 << k)] for k in range(9) if k != i]
            assert Counter(other) == {1:4, -1:4}
        cols.append(wht([int(x == v)-int(x == u) for x in range(512)]))
    assert len(host) == 18
    assert all(L[x] >= L[x | (1 << i)] for x in range(512) for i in range(9))
    raw = wht(L)
    assert all(t % 2 == 0 for t in raw + sum(cols, []))
    A = [a//2 for a in raw]
    B = [[b//2 for b in col] for col in cols]  # transpose, indexed by edge
    return L, host, A, B


def edge_identity(FW,A,Y,parts,theta):
    # Check the entropy part of (B1) for the private construction
    # as a multiplicative identity over positive rational numbers.
    terms = []
    def add(x,mult):
        if x and mult:
            terms.append((mult*x*x,1/Q(x*x)))
    for a,count in Counter(map(abs,FW[1:])).items():
        add(Q(a,len(FW)),count)
    for z in A:
        add(Q(z,256),-1)
        add(z,Q(1,65536))
    add(Q(1,256),-9*256)
    for z in Y[1:]:
        add(z,Q(-1,65536))
    for (w,_,_),t in zip(parts,theta):
        for a in w[1:]:
            add(Q(a,len(w)),Q(-1,256))
        add(t,Q(1,256))
    terms.append((Q(16,65536)*Y[0]**2,2))
    assert log_identity(terms)


def ag_test():
    L, host, A, B = ag_core()
    f = [L[x] or char(1 << host[x], y) for y in range(512) for x in range(512)]
    W, I, H = uniform(f)
    assert W[0] == 0 and I == Q(261, 128)
    assert sum(bool(t) for t in W) == 2770
    assert W[:512] == [1024*a for a in A]
    for i in range(9):
        col = wht([int(host.get(x) == i) for x in range(512)])
        assert W[512 << i:(512 << i)+512] == [t*512 for t in col]
    assert Q("6.776605309005978082519790221891") < H[0] <= H[1] < Q("6.776605309005978082519790221892")
    R = tuple(h/(I-1) for h in H)
    assert R[0] > Q("6.521845710923046575") and R[1] < Q("6.521845710923046576")
    print(f"B  AG(2,3) seed: I={I}, 2770 nonzero, H in {enc(H)}")
    print(f"   H/(I-1) in {enc(R)}")
    assert A.count(0) == 46
    for i, u in enumerate(B):
        assert sum(a*t for a,t in zip(A,u)) == 0
        slope = bounds((-2*a*t, a*a) for a,t in zip(A,u) if a and t)
        assert 32 < slope[0] <= slope[1] < 33
        for j, v in enumerate(B):
            assert sum(s*t for s,t in zip(u,v)) == 256*(i == j)
            assert sum(s*t for a,s,t in zip(A,u,v) if not a) == 27*(i == j)-3
            # bit_length(a*a) = 1 + floor(log2(a*a)) on nonzero entries
            assert sum((a*a).bit_length()*s*t for a,s,t in zip(A,u,v)) == 905*(i == j)+24
    bonus = (Q(92,4096)+9*Q(33**2,4*3680))/65536
    cap = R[1]+bonus/(I-1)
    assert cap < Q("6.521855818562")
    assert 905-11*27==608 and Q(608,16)>33 and Q(608+256*8,64)>33
    assert 608+256*12==3680 and AG_FLAT<AG_CANCEL<AG_GENERAL<Q("6.521855818562")
    print(f"   linear slope per edge (scaled) in {enc(slope, 15)}")
    print("   heterogeneous/shared recursion cap < 6.521855818562")
    # Truth tables with shared and separate data. Each gate has a distinguished bit 0.
    for shared in (False, True):
        for trial in range(4):
            k = 3 if shared else 2
            gates = []
            for j in range(9):
                if not shared and j >= 3:
                    gates.append([char(1, t) for t in range(2 << k)])
                else:
                    g = [-1,1]*(1 << k)
                    rng.shuffle(g)
                    gates.append(g)
            parts = [uniform(g) for g in gates]
            assert all(p[0][0] == 0 for p in parts)
            theta = [Q(p[0][1], 2 << k) for p in parts]
            def lift(x, y):
                if L[x]:
                    return L[x]
                i = host[x]
                z = (y >> (0 if shared else i*k)) & ((1 << k)-1)
                return gates[i][2*z+((x >> i) & 1)]
            data = k if shared else 3*k
            vals = [lift(x,y) for y in range(1 << data) for x in range(512)]
            FW, FI, FH = uniform(vals)
            assert FW[0] == 0 and FI == I+sum(p[1]-1 for p in parts)/256
            M = [a+sum(t*col[s] for t,col in zip(theta,B)) for s,a in enumerate(A)]
            assert FW[:512] == [a*(len(vals)//256) for a in M]
            corr = bounds([(z*z, 1/Q(z*z)) for z in M if z] +
                          [(-a*a, Q(1,a*a)) for a in A if a] +
                          [(-256*t*t, 1/(t*t)) for t in theta if t])
            assert corr[1] <= bonus*65536
            dis = tuple(H[j]+sum(p[2][j] for p in parts)/256+corr[j]/65536
                        for j in range(2))
            assert FH[0] <= dis[1]
            if shared:
                assert FH[1] < dis[0]
            else:
                assert dis[0] <= FH[1] and dis[1]-dis[0] < Q(1,10**35)
                edge_identity(FW,A,M,parts,theta)
    print("   4 disjoint and 4 shared balanced injections passed")
    return L,host,A,B,I,H,R



AG_FLAT = Q("6.521851213013")
AG_CANCEL = Q("6.52185121313")
AG_GENERAL = Q("6.521851272")


def ell(x):
    return bounds([(x*x,1/Q(x*x))]) if x else (Q(0),Q(0))


def curvature(a, radius):
    """Lower bound on log2(a^2) + g(t) throughout |a*t| <= radius."""
    assert a
    t = max(Q(-2),-radius/abs(a))
    y = (1+t)**2
    g = ((y*loglo(y) if y else 0)-2*t*LL)/(t*t)
    return Q(int(((loglo(a*a)+g)*UNIT)//1),UNIT)


def ag_cert(A,B,C,I,H):
    """Continuous nonlinear certificate. All inputs to quadratic forms rational."""
    t0 = Q("0.002713295442244")
    assert Q(1,5)+9*t0 < Q(9,40)
    def rowvals(t):
        return [a+t*sum(x) for a,x in zip(A,zip(*B))]
    Y = rowvals(t0)
    assert all(bool(a)==bool(y) for a,y in zip(A,Y))
    assert sum(not a for a in A[1:])==45
    M = bounds([(y*y,1/(y*y)) for y in Y if y]+[(-a*a,Q(1,a*a)) for a in A if a]+
               [(-256*9*t0*t0,1/(t0*t0))])
    assert Q("0.37467030") < M[0] <= M[1] < Q("0.37467032")
    for t,X in ((t0,Y),(Q(0),list(map(Q,A)))):
        for Z in B+C:
            ib = any(Z is col for col in B)
            assert sum(x*z for x,z in zip(X,Z))==256*t*ib
            terms = [(-2*x*z,x*x) for x,z in zip(X,Z) if x and z]
            if t and ib:
                terms.append((512*t,t*t))
            l,u = bounds(terms)
            if t:
                assert -Q(1,10**11)<l<=u<Q(1,10**11)
            elif ib:
                assert 32<l<=u<33
            else:
                assert -Q(1,10**30)<l<=u<Q(1,10**30)
                for mag in set(map(abs,A)):
                    assert sum(a*z for a,z in zip(A,Z) if abs(a)==mag)==0
    assert 18*Q(1,10**11)<Q(1,10**9)
    # Large-norm one-variable comparison, tangent at 1/300.
    t = Q(1,300)
    a = 1000-256*loghi(t*t)
    u = 33*t-a*t*t
    der = (33-2000*t+512*t*(loglo(t*t)+LL),33-2000*t+512*t*(loghi(t*t)+LU))
    assert 9*(u+max(d*d for d in der)/4000)<Q(1,2)
    assert 6>3*LU and Q(1000,8)>33
    assert loglo(225)>3*LU
    # Block comparisons. We also check the discrete zero-sector Gram matrices.
    for i in range(9):
        for j in range(9):
            def dot(P,Q_):
                return sum(u*v for u,v in zip(P[i],Q_[j]))
            assert dot(B,C)==0 and dot(B,B)==dot(C,C)==256*(i==j)
            assert sum(a*c for a,c in zip(A,C[i]))==0
    D = [[0 if i==j else (1 if i//3==j//3 or i%3==j%3 else -1)
          for j in range(9)] for i in range(9)]
    assert all(sum(d)==0 for d in D)
    assert all(sum(x*y for x,y in zip(D[i],D[j]))==9*(i==j)-1
               for i in range(9) for j in range(9))
    def matrix(U,V,w):
        return [[sum(x*y*z for x,y,z in zip(a,b,w)) for b in V] for a in U]
    def equicor(M):
        a,b = M[0][:2]
        assert all(m==(a if i==j else b) for i,row in enumerate(M) for j,m in enumerate(row))
        return a+8*b,a-b
    def cross(M):
        t = M[0][1]
        assert all(m==t*D[i][j] for i,row in enumerate(M) for j,m in enumerate(row))
        return 3*abs(t)
    Z = [int(i>0 and not x) for i,x in enumerate(A)]
    assert equicor(matrix(B,B,Z)) == (0,27)
    assert equicor(matrix(C,C,Z)) == (37,19)
    assert cross(matrix(B,C,Z)) == 15
    J0 = [
        (Q(9,40),50,0,0,'flat',AG_FLAT),
        (Q(9,40),23,0,0,'cancel',AG_CANCEL),
        (Q(9,40),14,0,0,'all',AG_GENERAL),
        (Q(1),11,45,Q(1,225),'all',AG_FLAT),
        (Q(3),3,150,Q(1,9),'all',AG_FLAT),
        (Q(9),1,50,1,'all',AG_FLAT),
    ]
    for radius,j,alpha,minnorm,kind,cap in J0:
        X = Y if not alpha else A
        # The largest claimed C gives the smallest quadratic margins for any C.
        w = [curvature(Q(x),radius) if x else ((LL-j) if i else 0)
             for i,x in enumerate(X)]
        bp,bt = equicor(matrix(B,B,w))
        if not alpha:
            bp += 256*(loglo(225)-3*LU)
            bt += 256*(loglo(225)-3*LU)
        cp,ct = equicor(matrix(C,C,w))
        cp += 9*(16+AG_GENERAL)-256*AG_GENERAL
        ct -= 256*AG_GENERAL
        mixed = cross(matrix(B,C,w))
        m = 1000 if alpha else 0
        assert bp>=m+alpha and bt>=m+alpha
        if kind!='flat':
            assert ct>alpha and (ct-alpha)*(bt-m-alpha)>=mixed*mixed
        if kind=='all':
            assert cp>=alpha
        bonus = 45*LU/2**j + (Q(1,2)-alpha*minnorm if alpha else M[1]+Q(1,10**9))
        assert H[1]+bonus/65536 < cap*(I-1), (j,bonus)
    print("   continuous caps: balanced < 6.521851213013, cancelling < 6.52185121313")
    print("   fully unbalanced recursive FEI+ cap 6.521851272")
    return M


def biased_edge_tests(seed):
    L,host,A,B,I,H,R = seed
    C = [[a//2 for a in wht([int(host.get(x)==j) for x in range(512)])] for j in range(9)]
    assert all(C[j][s]**2+B[j][s]**2==1 for j in range(9) for s in range(512))
    ag_cert(A,B,C,I,H)
    # Direct transforms: random small unbalanced children, with and without cancellation.
    for shared,cancel in product((False,True),repeat=2):
        for trial in range(3):
            aux = 2 if shared else 4
            gates = []
            for j in range(9):
                if j>=2 and not shared or cancel and j==8:
                    g = [char(1,x) for x in range(8)]
                elif cancel and j%2:
                    g = [-x for x in gates[-1]]
                    rng.shuffle(g)
                else:
                    k = rng.choice([0,1,2,3,5,6,7,8])
                    g = [1]*k+[-1]*(8-k)
                    rng.shuffle(g)
                gates.append(g)
            parts = [uniform(g) for g in gates]
            means = [Q(w[0][0],8) for w in parts]
            theta = [Q(w[0][1],8) for w in parts]
            assert all(abs(a)+abs(b)<=1 for a,b in zip(means,theta))
            assert not cancel or sum(means)==0
            def output(x,y):
                if L[x]:
                    return L[x]
                i = host[x]
                z = y if shared else (y>>(2*i)) & 3
                return gates[i][2*z+((x>>i)&1)]
            values = [output(x,y) for y in range(1<<aux) for x in range(512)]
            FW,FI,FH = uniform(values)
            Y = [a+sum(t*b[s]+u*c[s] for t,u,b,c in zip(theta,means,B,C)) for s,a in enumerate(A)]
            assert FW[:512]==[y*(len(values)//256) for y in Y] and Y[0]==sum(means)
            assert FI == I+sum(w[1]-1 for w in parts)/256
            FC = ell(Y[0]/256)
            corr = bounds([(y*y,1/Q(y*y)) for y in Y[1:] if y]+[(-a*a,Q(1,a*a)) for a in A if a]+
                          [(-256*t*t,1/(t*t)) for t in theta if t])
            child = [(p[2][0]-ell(mu)[1],p[2][1]-ell(mu)[0]) for p,mu in zip(parts,means)]
            pred = [H[j]+sum(v[j] for v in child)/256+(corr[j]-16*Y[0]**2)/65536 for j in (0,1)]
            if not shared or FH[1]-FC[0]>pred[0]:
                assert FH[0]-FC[1]<=pred[1] and pred[0]<=FH[1]-FC[0]
                edge_identity(FW,A,Y,parts,theta)
            assert FH[1]-FC[0]<=AG_GENERAL*(FI-1+(Y[0]/256)**2)
    print("   12 direct unbalanced edge transforms (including cancelling means and sharing) passed")



def vats_test(seed):
    # Coupled four-step spine benchmark. Keep the recursive intervals at 144 bits.
    L,host,A,B,I,H,R = seed
    assert all(A[1<<i]==57 for i in range(9))
    hist = Counter(zip(A,map(sum,zip(*B))))
    assert all(a or not d for a,d in hist)
    def outward(lo,hi):
        assert lo<=hi
        return Q((lo*UNIT)//1,UNIT),Q(-((-hi*UNIT)//1),UNIT)
    def phi(lo,hi):
        assert lo<=hi
        if not lo and not hi:
            return Q(0),Q(0)
        assert lo*hi>0
        a,b = sorted((lo*lo,hi*hi))
        l,u = -loghi(b),-loglo(a)
        return min(a*l,b*l),max(a*u,b*u)
    def bonus(m):
        l,r = m
        x,y = phi(l,r)
        lo,hi = -2304*y,-2304*x
        for (a,d),mult in hist.items():
            C = ell(a)
            D = phi(*sorted((a+d*l,a+d*r)))
            lo += mult*(D[0]-C[1])
            hi += mult*(D[1]-C[0])
        return lo/65536,hi/65536
    def S(t):
        return 1+t+t*t+t**3
    r = Q(9,256)
    n = 69
    p = Q(57,256)
    D = [S(p)*(I-1)]*2
    Hq = [S(p)*x for x in H]
    m = [p**4]*2
    for _ in range(20):
        bonus_pair = bonus(m)
        P = [(57+x)/256 for x in m]
        D = outward(*(S(x)*(I-1+r*y) for x,y in zip(P,D)))
        Hq = outward(*(S(x)*(y+z+r*w) for x,y,z,w in zip(P,H,bonus_pair,Hq)))
        m = outward(*(x**4 for x in P))
        n = 36*n-3
    Rq = Hq[0]/D[1],Hq[1]/D[0]
    assert n==921211337934031044903637042728609
    assert Q("6.5218511673478223970843577983347491")<Rq[0]<=Rq[1]<Q("6.5218511673478223970843577983347492")
    print("   Vats Q20 replay: H/(I-1) in",enc(Rq,34))


def symmetric_cores():
    """All balanced symmetric gates with at most 20 fair inputs, modulo negation."""
    total = 0
    best, winner = (Q(0), Q(0)), None
    for n in range(1,21):
        N = 1 << n
        sizes = [comb(n,j) for j in range(n+1)]
        def signchoices(j, rem, good):
            if rem < 0 or rem > sum(sizes[j:]):
                return
            if j == n+1:
                yield good
            else:
                yield from signchoices(j+1,rem,good)
                yield from signchoices(j+1,rem-sizes[j],good+[j])
        matrices = [[sum((-1)**s*comb(k,s)*comb(n-k,j-s)
                         for s in range(max(0,j-n+k),min(k,j)+1))
                     for j in range(n+1)] for k in range(n+1)]
        for good in signchoices(1,N//2-1,[0]):
            total += 1
            W = [2*sum(row[j] for j in good)-N*(k==0)
                 for k,row in enumerate(matrices)]
            assert W[0]==0 and sum(u*a*a for u,a in zip(sizes,W))==N*N
            I = Q(sum(k*u*a*a for k,(u,a) in enumerate(zip(sizes,W))),N*N)
            assert I == Q(2*n*sum(comb(n-1,j) for j in range(n)
                                  if (j in good) != (j+1 in good)), N)
            if I==1:
                continue
            R = bounds((Q(u*a*a,N*N)/(I-1),Q(N*N,a*a)) for u,a in zip(sizes,W) if a)
            assert R[1]<=4
            if R[0]>best[0]:
                best,winner = R,(n,good)
    assert total==1051 and best==(4,4) and winner==(3,[0,1])
    print("   1051 symmetric gates modulo negation, n <= 20: max H/(I-1) = 4 for I > 1")


def matrix_cores(seed,A):
    """Enumerate all balanced invariant trinary labels with <=11 independent holes."""
    sym = list(permutations(range(3)))
    unseen, orbits = set(range(512)), []
    while unseen:
        x = min(unseen)
        orb = set()
        for r,c in product(sym, repeat=2):
            for d in (0,1):
                orb.add(sum(((x>>(3*i+j)) & 1) << (3*r[(i,j)[d]]+c[(j,i)[d]])
                            for i in range(3) for j in range(3)))
        assert orb <= unseen
        unseen -= orb
        orbits.append(orb)
    assert len(orbits) == 26
    sizes = [len(o) for o in orbits]
    masks = [sum(1<<x for x in o) for o in orbits]
    even = ((1<<512)-1)//3
    def flip(m):
        return ((m & even)<<1) | ((m>>1) & even)
    def zero_sets(a=0, mask=0, sz=0):
        if not sz%2:
            yield mask,sz
        for j in range(a,len(sizes)):
            if sz+sizes[j]<=22:
                yield from zero_sets(j+1,mask|masks[j],sz+sizes[j])
    def by_weight(group):
        ways = {0:[(0,0)]}
        for m in group:
            with_m = {k+m.bit_count():[(a|m,b|flip(m)) for a,b in arr] for k,arr in ways.items()}
            for k,arr in with_m.items():
                ways.setdefault(k,[]).extend(arr)
        return ways
    # Walsh sums on orbit representatives.
    columns = [[sum(char(min(so),x) for x in xo) for xo in orbits] for so in orbits]
    total = slow = wins = patterns = 0
    seed_hist = Counter(abs(2*t) for t in A)
    near = Q(0)
    upper = Q(0)
    for holes,h in zero_sets():
        deg = [sum((holes>>(x^(1<<i)))&1 for i in range(9)) for x in range(512) if holes>>x&1]
        pairs = sum(deg)//2
        if max(deg,default=0)>1 or h-pairs>11:
            continue
        singles = h-2*pairs
        rest = [m for m in masks if not (m & holes)]
        fixed = ((1<<512)-1) ^ holes
        a,b = by_weight(rest[1::2]),by_weight(rest[2::2])
        anchor = rest[0]
        fixed_edge = (fixed&flip(holes)).bit_count()
        aux_H = Q(18*singles+32*pairs,512)
        # Core-only entropy <= 9 + 1 (= mass entropy + at most nine conditional bits).
        assert LU/EL < 1
        ent_cap = 10 + aux_H
        skip = (512*ent_cap)//6+512
        before = total
        for k,arr in a.items():
            dest = b.get((512-h)//2-anchor.bit_count()-k,())
            if not dest:
                continue
            anchor_neg_flip = flip(fixed ^ anchor)
            for pos1,fp1 in arr:
                pre = pos1|anchor
                back = anchor_neg_flip ^ fp1
                for pos2,fp2 in dest:
                    total += 1
                    pos = pre|pos2
                    opp = (pos & (back ^ fp2)).bit_count()
                    I512 = 9*(2*opp+fixed_edge)+h
                    if I512>skip:
                        continue
                    slow += 1
                    signs = [0 if holes&m else 1 if pos&m else -1 for m in masks]
                    W = [sum(x*t for x,t in zip(row,signs)) for row in columns]
                    assert W[0]==0 and sum(a*a*d for a,d in zip(W,sizes))==512*(512-h)
                    assert sum(a*a*d*min(o).bit_count() for a,d,o in zip(W,sizes,orbits)) + (
                        512*(Q(11,2)*singles+10*pairs)) == I512*512
                    assert I512>512
                    lo,hi = bounds((Q(d*a*a,512**2),Q(512**2,a*a))
                                   for d,a in zip(sizes,W) if a)
                    rlo,rhi = [(z+aux_H)*512/(I512-512) for z in (lo,hi)]
                    if rhi>=seed[0]:
                        assert rlo<=seed[1] and pairs==9 and singles==0 and I512==1044
                        assert Counter(abs(x) for x,d in zip(W,sizes) for _ in range(d)) == seed_hist
                        wins += 1
                        upper = max(upper,rhi)
                    else:
                        near = max(near,rhi)
        if total > before:
            patterns += 1
    assert (patterns,total,slow,wins)==(14,1544688,658,2) and near<Q("6.403")
    print("   1544688 invariant cores modulo negation: two seed spectra, all others < 6.403")



def small_children():
    # Up through arity four by padding. Negate so the last point is positive.
    charge = [0]+[k*k*log_bounds(Q(256,k*k))[1] for k in range(1,17)]
    for table in range(1<<15):
        W = wht([char(table,1<<x) for x in range(16)])
        excess = sum((s.bit_count()-1)*v*v for s,v in enumerate(W) if s)
        assert 10*sum(charge[abs(v)] for v in W[1:])<=63*UNIT*excess
    print("   all fair child truth tables through arity 4: corrected ratio <= 6.3")





def tree_case(q,block,trial):
    n = len(q)
    space = 1<<n
    size = 2 if block else 1
    mu,nu = product_data(q)
    nodes = []
    rng0 = Random(997*trial+6619+10000*size)
    # Construct and evaluate the tree including unreachable syntactic choices.
    def construct(avail,anc,path,events):
        if not avail or (trial%3==1 and anc and rng0.randrange(7)==0):
            return [rng0.choice((-1,1))]*space,None
        shape = min(size,len(avail))
        use = sorted(rng0.sample(avail,shape))
        R = sum(1<<j for j in use)
        scope = tuple(use)
        def rescale(m):
            return sum(1<<use[i] for i in bits(m))
        def localize(m):
            return sum(1<<i for i,j in enumerate(scope) if m>>j&1)
        if shape==1:
            test = [1,-1]
        else:
            test = [1,-1]+[rng0.choice([-1,1]),rng0.choice([-1,1])]
        qv = [q[i] for i in use]
        tmu,tn,tu,tp,di,th = profile(test,qv)
        assert any(z and mask for mask,z in enumerate(tp))
        localP = {rescale(mask):p for mask,p in enumerate(tp)}
        tar = {1:(1+tu[0])/2,-1:(1-tu[0])/2}
        ftest = [test[localize(x)] for x in range(space)]
        norm = sum(w*int(b) for b,w in zip(path,mu))
        obj = dict(R=R,path=path,events=events,P=localP,pi=norm,
                   test=test,qv=qv,prob=tar,anc=anc,branches={},child={})
        nodes.append(obj)
        free = [i for i in avail if i not in use]
        for sign in (-1,1):
            smaller = [b and ftest[x]==sign for x,b in enumerate(path)]
            g,o = construct(free,anc|R,smaller,events+[(obj,tar[sign])])
            obj["branches"][sign]=g
            obj["child"][sign]=o
        obj["sigma"] = sum(w for w,x,y in zip(mu,obj["branches"][-1],obj["branches"][1]) if x!=y)
        return [obj["branches"][t][x] for x,t in enumerate(ftest)],obj
    f,root = construct(list(range(n)),0,[True]*space,[])
    _,_,U,P,D,H = profile(f,q)
    delta = sum(D)-1+P[0]
    W = 1-P[0]-sum(P[1<<i] for i in range(n))
    J = W+delta
    read = max(sum(int(bool(node["R"]&(1<<i))) for node in nodes) for i in range(n))
    V = 1-P[0]
    localJ = localDelta = stepVar = Q(0)
    localD = [Q(0)]*n
    from_last = [[] for _ in range(space)]
    deriv_terms = []
    rare = -1 if U[0]>=0 else 1
    for node in nodes:
        R,pi,probs = node["R"],node["pi"],node["prob"]
        branch = node["branches"]
        sigma = node["sigma"]
        coeff = normalized(node["test"],node["qv"])
        lut = {sum(1<<j for k,j in enumerate(bits(R)) if B>>k&1):x for B,x in enumerate(coeff)}
        prefix = normalized([int(z) for z in node["path"]],q)
        assert prefix[0]==pi and all(not x or (B&node["anc"])==B for B,x in enumerate(prefix))
        d = sum(w*Q(x-y,2) for w,x,y in zip(mu,branch[1],branch[-1]))
        h = {t:sum((w for w,z in zip(mu,branch[t]) if z==rare),Q(0)) for t in (1,-1)}
        assert abs(d)<=sigma and d==rare*(h[1]-h[-1])
        v = 1-node["P"][0]
        stepVar += pi*v*d*d
        for i in bits(R):
            di = sum(p for B,p in node["P"].items() if B>>i&1)
            localD[i] += pi*sigma*di
            localJ += pi*sigma*(di-node["P"][1<<i])
        localDelta += pi*sigma*sum((B.bit_count()-1)*p for B,p in node["P"].items() if B)
        for mask,power in node["P"].items():
            if mask and power:
                deriv_terms.append((-pi*sigma*power,power/nu[mask]))
        for den in [2,4,8]:
            eps = Q(1,den)
            lam = eps/4
            marks = sum(power*lam**B.bit_count()/2*root_bounds(2**(B.bit_count()-1),den)[1]
                        for B,power in node["P"].items() if B)
            for x in probs.values():
                # Independent rational upper bound on the unmarked move.
                y = x*root_bounds(x,den,1<<512)[1]
                assert y+marks<=x-eps*v/8
            assert sum(eps*v*y/8 for y in h.values())>=eps*v*abs(d)/8
        for A,alpha in enumerate(prefix):
            if not alpha:
                continue
            assert not A&R
            base = phase = Q(1)
            for entry,t in node["events"]:
                B = A&entry["R"]
                if not B:
                    base *= t
                else:
                    base *= entry["P"][B]/(4*nu[B])
                    phase *= entry["P"][B]/nu[B]
            # Empty factors were probabilities and nonempty ones squared.
            direct = prod(t for entry,t in node["events"] if not entry["R"]&A)
            assert base*direct==alpha**2
            for B,b in lut.items():
                if not B or not d*b:
                    continue
                from_last[A|B].append((d*alpha*b,phase*b*b))
    assert localD==D and localJ<=J and localDelta<=delta and stepVar==V
    count = 0
    for S,row in enumerate(from_last):
        if not S:
            continue
        assert sum(a for a,r in row)==U[S]
        assert len(row)<=read*S.bit_count()
        count += len(row)
        deriv_terms.extend((nu[S]*U[S]*a,r) for a,r in row)
    assert log_identity(deriv_terms)
    for den in [2,4,8]:
        lam=Q(1,4*den)
        split=added=Q(0)
        for S,row in enumerate(from_last):
            k=S.bit_count()
            if not row:
                continue
            assert 0<k<=2**(k-1)
            for x,t in row:
                val=x**(2*den+2)*t**(den-1)
                w=nu[S]*lam**(k-1)
                split += w*root_bounds(val*4**(k-1),2*den,1<<512)[1]
                added += w*root_bounds(val*len(row)**2,2*den,1<<512)[1]
        assert split<=4*den*V
        assert added<=4*den*root_bounds(read,den)[0]*V
        base = Q(10) if block else Q(0)
        assert H[1]<=base*delta+Q(2*den,den-1)*(
            loglo(4*den)*delta+(loglo(4*den)+loglo(read)/den)*V)
    assert H[1]<=(base+10+4*loglo(8+loglo(read)))*delta
    return count


def adaptive_tests():
    accounts = 0
    for i in range(24):
        n = 4+(i%3)
        q = ([HALF]*n if i%4==0 else [HALF,Q(1,2**36),Q(8,9),Q(2,7),Q(1,64),1-Q(1,2**48)][:n])
        accounts += tree_case(q,i>=12,i)
    assert accounts>200
    print(f"   24 adaptive trees, {accounts} last-node terms, complex derivative and power bounds passed")



def survival_test():
    # Prefix of n literal predicates. The last query is pivotal at exactly d-1 successes.
    for n,t,d in [(192,HALF,1),(160,Q(3,4),2),(144,Q(7,8),3)]:
        vals = [int(j==d-1) for j in range(n+1)]
        rho = comb(n,d-1)*t**(d-1)*(1-t)**(n+1-d)
        u = orbit_transform(vals,t)
        v = 4*t*(1-t)
        P = [comb(n,k)*v**k*a*a for k,a in enumerate(u)]
        assert sum(P)==rho
        cut = n*t/(32*d)
        assert cut>1
        tail = sum(p for k,p in enumerate(P) if k+1<cut)/rho
        assert tail>0 and loghi(tail)<=-6*d*cut
        pgf = sum(p/2**k for k,p in enumerate(P))/rho
        assert nhi(pgf)<=(d-1)*NL-n*t/6
        for s in range(n+1):
            # Cauchy--Schwarz projection on a specified s-subset of the earlier labels.
            event = sum(comb(s,k)*t**k*(1-t)**(s-k) for k in range(min(s,d-1)+1))
            empty = sum(comb(n-s,k)*v**k*u[k]**2 for k in range(n-s+1))
            assert empty<=rho*event and event<=2**(d-1)*(1-t/2)**s
    print("   3 first-success spectral survival orbits with nonempty low-degree tails passed")


@lru_cache(maxsize=6000)
def positive_root(x,d):
    return root_bounds(x,d)[1]


def moment_test(f,q,den=16):
    mu,nu,u,P,D,H = profile(f,q)
    delta = sum(D)-1+P[0]
    cost = sum(s.bit_count()*p*(positive_root(nu[s]/p,den*s.bit_count())-1)
               for s,p in enumerate(P) if s and p)
    return cost,delta


def moment_composition_test():
    # All outer truth tables and random children on two-sign blocks.
    count = 0
    rng.seed(18419)
    for it in range(20):
        q = ([HALF]*4 if it%3==0 else [Q(1,2**30),Q(4,9),Q(1,17),Q(19,20)])
        kids = [[1,-1]+[rng.choice([-1,1]),rng.choice([-1,1])] for j in range(2)]
        oq = [(1-normalized(g,q[2*i:2*i+2])[0])/2 for i,g in enumerate(kids)]
        for table in range(16):
            outer = [char(table,1<<x) for x in range(4)]
            M,D = moment_test(compose(outer,kids),q,64)
            for g,law in [(outer,oq),(kids[0],q[:2]),(kids[1],q[2:])]:
                h,d = moment_test(g,law)
                assert h<=15*d
            assert M<=15*D/(4*(1-HALF/4))
            count += 1
    print(f"   {count} composition moment tests passed")




def root_dominance(lhs,rhs,d):
    # Compare sums c*x**(1/d) including very rare rows.
    for scale in [UNIT,1<<512,1<<1536]:
        lower = sum(w*root_bounds(x,d,scale)[0] for w,x in rhs)
        upper = sum(w*root_bounds(x,d,scale)[1] for w,x in lhs)
        if upper<=lower:
            return
    raise AssertionError((d,upper-lower))


def partition_case(f,q,mask,moments=True):
    """Check all terms of the block proof on a biased two-way split."""
    mu,nu,u,P,D,H = profile(f,q)
    N = len(f)
    mx,my = mask,(N-1)^mask
    def space(A):
        law = [q[j] for j in bits(A)]
        return sorted(subs(A)),law,product_data(law)[0]
    X,lx,wx = space(mx)
    Y,ly,wy = space(my)
    mix = [(S,t) for S,t in enumerate(P) if t and S&mx and S&my]
    z = sum((p for _,p in mix),Q(0))
    K = sum((S.bit_count()*p for S,p in mix),Q(0))
    prx = {a:sum(P[a|b] for b in Y) for a in X}
    pry = {b:sum(P[a|b] for a in X) for b in Y}
    assert (1-prx[0])*(1-pry[0]) <= 4*z
    # Distance proof on indicator rows, with all expectations taken directly.
    rows = [sum(w for y,w in zip(Y,wy) if f[x|y]>0) for x in X]
    avar = Q(0)
    for x,r,p in zip(X,rows,wx):
        avg = Q(0)
        for t,s,weight in zip(X,rows,wx):
            d = sum((w for y,w in zip(Y,wy) if f[x|y]!=f[t|y]),Q(0))
            assert abs(r-s)<=d and 1-abs(r-s)>=r*(1-r)+s*(1-s)
            avg += weight*d
            avar += p*weight*(d-(r-s)**2)
        assert avg>=(1-prx[0])/4
    assert 2*avar==z
    M = sum(D)-1+P[0]
    J = sum(D)-sum(P[1<<i] for i in range(len(q)))
    Hout = [(p,nu[S]/p) for S,p in enumerate(P) if S and p]
    dh = []
    gm = Q(0)
    dloc = Q(0)
    refs = {}
    # The explicit density Gamma_B(A) and the two different moment references.
    for b in Y:
        if not b or not pry[b]:
            continue
        for a in X:
            coef = sum(sum(P[c|b] for c in X if c&T==T)/nu[T] for T in subs(a))/pry[b]
            assert coef>=1
            if a:
                refs[0,a,b] = pry[b]*coef/2**(a.bit_count()+1)
                refs[1,b,a] = P[a|b]/(2*pry[b]*coef)
                assert refs[0,a,b]*refs[1,b,a]==P[a|b]/2**(a.bit_count()+2)
    Ls = {}
    dual_rows = 0
    for side,(xs,ys,law,weight,px) in enumerate(((X,Y,lx,wy,prx),(Y,X,ly,wx,pry))):
        vals = [normalized([f[x|y] for x in xs],law) for y in ys]
        other = my if side==0 else mx
        ys_law = [q[j] for j in bits(other)]
        skew = [1<<j for j in bits(other) if q[j]!=HALF]
        for j,a in enumerate(xs):
            pa = px[a]
            if not a or not pa:
                continue
            da = a.bit_count()
            coeff = [table[j] for table in vals]
            assert normalized(coeff,ys_law)==[u[a|b] for b in ys]
            part = [(w*nu[a]*v*v,1/(v*v)) for w,v in zip(weight,coeff) if v]
            assert sum(t for t,x in part)==pa
            dh.extend(part)
            dloc += (da-1)*pa
            if moments:
                gm += sum(da*t*(root_bounds(x,8*da)[0]-1) for t,x in part)
            cond = {b:P[a|b]/pa for b in ys}
            # With one skewed bit the dual optimizer can be found exactly.
            # In more general rows the true conditional law is a trial pi
            # satisfying the second and empty-mass requirements for (B4).
            if len(skew)<=1:
                dual_rows += 1
                pi = {0:Q(1)}
                if skew:
                    bit = skew[0]
                    chance = sum(w for b,w in cond.items() if b&bit)
                    pi[bit] = max(Q(0),(chance-nu[bit])/(1-nu[bit]))
                    pi[0] -= pi[bit]
            else:
                pi = cond
            assert sum(pi.values())==1 and pi[0]>=cond[0]
            assert all(p<=sum(t for b,t in cond.items() if b&T==T) for T,p in pi.items())
            L = {b:sum(w/nu[T] for T,w in pi.items() if b&T==T) for b in ys}
            for b in ys:
                Ls[side,a,b]=L[b]
            # (B2) for the explicit reference. Independently use the dual one when exact.
            R = {b:(HALF if not b else refs.get((side,a,b),Q(0))) for b in ys}
            candidates = [R]
            if len(skew)<=1:
                dual = {b:w/L[b] if w else Q(0) for b,w in cond.items()}
                candidates.append(dual)
                assert all(sum(val for b,val in dual.items() if b&T==T)==nu[T]
                           for T,p in pi.items() if p)
            for ref in candidates:
                assert all(sum(val for b,val in ref.items() if b&T==T)<=nu[T] for T in ys)
                costs = [(p,t) for p,t in part]+[(-pa,nu[a]/pa)]
                costs.extend((P[a|b],28**b.bit_count()*w/ref[b]) for b,w in cond.items() if w)
                check_log_nonnegative(costs)
            if moments:
                shift = round(u[a]) if da==1 else 0
                powers = {b:P[a|b] for b in ys}
                powers[0]=nu[a]*(u[a]-shift)**2
                for d in (3,8*da):
                    lhs=[(Q(1),p**(d-1)*R[b]/28**b.bit_count()) for b,p in powers.items() if p]
                    rhs=[(w,(nu[a]*(c-shift)**2)**(d-1)) for w,c in zip(weight,coeff)]
                    root_dominance(lhs,rhs,d)
    assert dloc+z==M
    cross = Q(0)
    checks = []
    for a,b in product(X[1:],Y[1:]):
        if not prx[a] or not pry[b]:
            continue
        k = a.bit_count()+b.bit_count()
        t = prx[a]*pry[b]*Ls[0,a,b]*Ls[1,b,a]
        cross += t*root_bounds(Q(1,1<<k))[1]
        if P[a|b]:
            assert t>0
            checks.append((P[a|b],t/P[a|b]))
    assert cross<=4*z
    checks = [(-p,x) for p,x in checks]+[(2*z+K/2,2)]
    check_log_nonnegative(checks)
    # Work with exact logarithmic terms to avoid subtraction of rounded entropies.
    target = dh+[(-p,x) for p,x in Hout]+[(2*z,EL),(2*z+K/2,2),(K,28)]
    check_log_nonnegative(target)
    if moments:
        m,d = moment_test(f,q,8)
        assert d==M
        assert m<=root_bounds(112,8)[0]*(gm+5*J)+J/4
    return dual_rows


def partition_tests():
    r = Random(18474)
    runs = exact = 0
    for n in (2,3):
        q = [Q(1,2**107),Q(6,7),HALF][:n]
        for table in range(1<<(1<<n)):
            f = [char(table,1<<x) for x in range(1<<n)]
            exact += partition_case(f,q,1,n==2 or table%8==0)
            runs += 1
    for j in range(32):
        n = 4+j%3
        q = [r.choice([Q(1,2**75),Q(1,5),HALF,Q(7,8),1-Q(1,2**44)]) for _ in range(n)]
        A = (1<<(n//2))-1
        if j%3==0:
            f = [1 if (x==0 or x==(1<<n)-1) else -1 for x in range(1<<n)]
        elif j%3==1:
            f = [r.choice([-1,1]) for x in range(1<<n)]
        else:
            G = [(1<<i|1<<j0,r.randrange(-3,4))
                 for i in bits(A) for j0 in bits(((1<<n)-1)^A)]
            f = [1 if sum(w*char(t,x) for t,w in G)>=0 else -1 for x in range(1<<n)]
            mu,nu,u,P,D,H=profile(f,q)
            assert H[1]<=(6*LL+2+Q(17,8))*(sum(D)-1+P[0])
        exact += partition_case(f,q,A,True)
        runs += 1
    print(f"   {runs} biased splits, {exact} exactly optimized rows, block entropy and moment tests passed")


def degree_weights():
    # A finite prefix of (U2), followed by an analytic convex tail.
    h=[Q(0),Q(1)]
    for k in range(2,64):
        mean=sum(comb(k,j)*h[max(j,k-j)]*(Q(15,16) if min(j,k-j)==1 else Q(1))
                 for j in range(1,k))/2**k
        h.append(min(h[-1],Q((mean*UNIT)//2,UNIT)))
        assert 0<2*h[-1]<=mean and k*h[-1]>=Q(1,20)
        if k>=32:
            assert h[k]*20*(k-3*root_bounds(k)[1])>=1
    assert h[-1]>=1/(20*(64-3*root_bounds(64)[1]))
    assert 3*root_bounds(2)[0]-4>Q(1,5)
    assert Q(2*65*8,2**64)<=Q(1,5)
    assert Q(66,65)**2*Q(65,64)<4
    assert Q(3,4)/root_bounds(32)[0]<HALF and 1-Q(3,2)/root_bounds(32)[0]>HALF
    # Extra cross-check by the full binomial distribution, independent of Jensen.
    for k in range(64,161):
        h.append(1/(20*(k-3*root_bounds(k)[0])))
        upper=1/(20*(k-3*root_bounds(k)[1]))
        assert h[k-1]>=upper and k*h[k]>=Q(1,20)
        assert sum(comb(k,j)*h[max(j,k-j)] for j in range(2,k-1))>=2**(k+1)*upper
    return h


@lru_cache(maxsize=1)
def degree_prefix():
    return degree_weights()



DOUBLE_G=Q(69,4)


def clip_weight(k,upper):
    if not k:
        return Q(0)
    return 7*(k-1)+12*(k-root_bounds(k,3)[not upper])


def cap_level(k,upper):
    return 2*k*(loghi if upper else loglo)(k) if k else Q(0)


def degree_gap(k,j):
    # Upper bound in nats on T(k,j).
    if j in (0,k):
        return Q(0)
    return max(0,2*k+cap_level(j,1)+cap_level(k-j,1)-cap_level(k,0))


def ordinary_charge(j,b):
    if not j:
        return Q(0)
    if j==1:
        return Q(2*b)
    a,c=root_bounds(j,3)
    return NU+Q(7,3)*max(2,c)+Q(8,9)*b/max(2,a)**2


def clip_product_step(k,j):
    b=k-j
    K=nhi(DOUBLE_G)+NU/2
    y=clip_weight(j,1)+clip_weight(b,1)
    y+=(Q(14,3)+NU)*(int(j>0)+int(b>0))
    if j and b:
        y+=degree_gap(k,j)+(K-2)*k
    return y


def universal_constants():
    assert Q(3,2)**5==Q(243,32) and Q(15,16)**3*9<=Q(243,32)
    assert Q(7,2)**2+5==DOUBLE_G and 1+2/HALF==5
    af=root_bounds(Q(243,32),3)[1]
    ap=root_bounds(2*DOUBLE_G**2,6)[1]
    assert af<2 and 40*root_bounds(4,3)[1]*af/(2-af)<4096
    assert 40*root_bounds(4,3)[1]*ap/(2-af)<5600
    assert len(degree_prefix())==161
    assert HALF*Q(3,2)**3<Q(7,6)**4
    assert Q(2,3)/(1-HALF**2)==Q(8,9)
    for k in range(2,65):
        cost=(2+4/EL)*(1-Q(2,1<<k))
        right=clip_weight(k,0)
        for j in range(k+1):
            t=Q(comb(k,j),1<<k)
            b=k-j
            cost+=t*(degree_gap(k,j)+ordinary_charge(j,b)+ordinary_charge(b,j))
            right-=t*(clip_weight(j,1)+clip_weight(b,1))
        assert cost<right,(k,cost,right)
    assert 4*64*63*16<=2**64 and 65<2*63
    assert (Q(16,9)**3*Q(3,2)**2*HALF)<8
    slope=12*(root_bounds(4,3)[0]*(1-Q(2,3*64))-1)
    s=2+Q(7,3)*root_bounds(4,3)[1]
    c=2+4/EL+Q(1,16)+2*NU+2*LU+Q(14,3)*(2-root_bounds(2,3)[0])
    assert slope>s and 7*(1-Q(1,2**63))+4*slope>c+4*s
    assert nlo(DOUBLE_G)+NL/2>2
    for k in range(2,10):
        total=(2+4/EL)*k+sum(Q(comb(k,j),1<<k)*clip_product_step(k,j)
                                for j in range(k+1))
        assert total<25*(k-1)
    slope=19+nhi(DOUBLE_G)+NU/2+4/EL
    c=-19*(1+Q(7,8))+2*(Q(14,3)+NU)+2*LU
    assert slope<25 and c+slope*4<25*3
    assert (4+nhi(4)+3/EL+Q(2,3))*LU+loghi(36)<16
    assert 16+27*LU<55 and 16+21*LU<47
    assert 2/(2+NL)<Q(743,1000) and loghi(3)<2
    print("   degree weights 2..63 and continuation through 160, moment constants 4096 and 5600 certified")
    print("   clipped costs (S3)-(S5), analytic tails, dimension coefficient 2/(2+ln 2) < 0.743 certified")


def clip_value(mass,k,pi=1,up=True):
    if not mass:
        return Q(0)
    return mass*max(0,(nhi if up else nlo)(pi/mass)-cap_level(k,not up))


def row_contraction(j,pi,power,ref2,measure,mean,fair):
    """Test (S3) directly and the power bound. The weights in measure are
    conditional probabilities, the values are unscaled fair coefficients."""
    assert j>0 and pi>0 and sum(w for w,x in measure)==1
    assert sum(w*x for w,x in measure)==mean
    assert pi*sum(w*x*x for w,x in measure)==sum(power.values())
    shift=mean if j==1 else 0
    degree=3*j
    gf=(9 if j==1 else Q(243,32)) if fair else DOUBLE_G
    if fair:
        assert (1-Q(2,degree))**(degree-1)*gf>=1
    lhs=[(Q(1),power[b]**(2*(degree-1))*ref/gf**(2*b.bit_count()))
         for b,ref in ref2.items()]
    rhs=[(w,(pi*(x-shift)**2)**(2*(degree-1))) for w,x in measure]
    root_dominance(lhs,rhs,2*degree)
    # The clipped argument uses a different exponent from the power estimate.
    # Take half of the mixed references, and a half atom at zero if j>=2.
    r={b:x/4 for b,x in ref2.items()}
    if j>=2:
        r[0]=Q(1,4)
    vals=[(w,pi*(x-shift)**2) for w,x in measure]
    m=sum(w*x for w,x in vals)
    assert m==sum(w for b,w in power.items() if b or j>=2)
    if fair:
        lo,hi=root_bounds(j,3)
        la,lb=Q(1)/max(2,hi),Q(1)/max(2,lo)
        lg=nlo((1+la)/(1-la))/la
        assert nhi((1+lb)/(1-lb))/lb<=2+Q(8,9)*lb**2
    else:
        lb=HALF
        lg=nlo(DOUBLE_G)
    total=Q(0)
    for b,x in r.items():
        w=power.get(b,0)
        if w and x:
            total+=w*max(0,nhi(pi*pi*x/(w*w))/2-lg*b.bit_count()-cap_level(j,0))
    spatial=sum(w*clip_value(x,j,pi,False) for w,x in vals)
    assert total<=spatial+Q(7,3)*m/lb


def two_sample_case(f,q):
    """Enumerate all pair restrictions, independently of the spectral split."""
    mu,nu,u,P,D,H=profile(f,q)
    n=len(q)
    N=1<<n
    pi=[v/2**A.bit_count() for A,v in enumerate(nu)]
    table={A:[] for A in range(N)}
    second=Counter()
    # Enumerate pair states: fixed plus, fixed minus, or one of each.
    # These have probabilities (1-p)^2, p^2 and 2p(1-p).
    mass=Q(0)
    for R in range(N):
        xs=sorted(subs(R))
        for y in subs((N-1)^R):
            t=pi[R]*prod((p if y>>i&1 else 1-p)**2 for i,p in enumerate(q)
                         if not R>>i&1)
            w=wht([f[x|y] for x in xs])
            z=[(0 if R>>i&1 else char(1<<i,y))-(1-2*p) for i,p in enumerate(q)]
            poly=products([1]*n,z)
            mass+=t
            for A,raw in zip(xs,w):
                c=Q(raw,len(xs))
                # Direct synthesis in the mean of the two centered inputs.
                assert c==sum(u[A|B]*poly[B] for B in subs((N-1)^A))
                table[A].append((t/pi[A],c))
                second[A]+=t*c*c
    assert mass==1 and sum(second.values())==1
    split={a:{b:P[a|b]/2**(a|b).bit_count() for b in subs((N-1)^a)
              if P[a|b]} for a in range(N)}
    marg={A:sum(x.values(),Q(0)) for A,x in split.items()}
    assert all(marg[A]==second[A] for A in range(N))
    assert all(w==split[B][A] for A,row in split.items() for B,w in row.items())
    chi=sum(w for A,row in split.items() if A for B,w in row.items() if B)
    assert 2*sum(w*A.bit_count() for A,w in marg.items())==sum(D)
    delta=sum(D)-1+P[0]
    assert 2*sum(w*(A.bit_count()-1) for A,w in marg.items() if A)==delta-chi
    factors={}
    for A,d in split.items():
        if not A or not marg[A]:
            continue
        for B,w in d.items():
            if B:
                factors[A,B]=sum(sum(t for b,t in d.items() if b&U==U)/pi[U]
                                  for U in subs(B))/marg[A]
    h=degree_prefix()
    mixed=psi=target=Q(0)
    rows=0
    for A,p in marg.items():
        k=A.bit_count()
        if not k or not p:
            continue
        ref2={}
        am={}
        for B,w in split[A].items():
            if not B:
                continue
            d=B.bit_count()
            u1=marg[B]*factors[B,A]/2**k
            u2=w/(marg[A]*factors[A,B])
            am[B]=(u1+u2)/2
            ref2[B]=u1*u2
            assert ref2[B]<=am[B]**2
            assert ref2[B]*(marg[A]*factors[A,B]/2**d)*(w/(marg[B]*factors[B,A]))==w*w/2**(k+d)
            factor=Q(15,16) if min(k,d)==1 else Q(1)
            mixed+=factor*(k+d)*h[max(k,d)]*w*root_bounds(nu[A|B]/P[A|B],3*(k+d))[1]
        assert all(sum(val for B,val in am.items() if B&T==T)<=pi[T] for T in subs((N-1)^A))
        row_contraction(k,pi[A],split[A],ref2,table[A],u[A],False)
        if k>=2:
            for t,x in table[A]:
                if x:
                    target+=2*t*pi[A]*k*h[k]*x*x*root_bounds(1/(x*x),3*k)[0]
        rows+=1
    J=delta+sum(p for S,p in enumerate(P) if S.bit_count()>=2)
    target+=root_bounds(4,3)[0]*J
    if delta:
        assert mixed<=root_bounds(2*DOUBLE_G**2,6)[0]*target
    return rows


def universal_case(f,q,all_splits=True):
    n=len(q)
    h=degree_prefix()
    N=1<<n
    mu,nu,u,P,D,H=profile(f,q)
    delta=sum(D)-1+P[0]
    W=sum(p for S,p in enumerate(P) if S.bit_count()>=2)
    J=delta+W
    fair=all(t==HALF for t in q)
    def potential(powers,variances,up):
        return sum((k*h[k]*p*root_bounds(variances[S]/p,3*k)[up]
                    for S,p in enumerate(powers) if p and (k:=S.bit_count())>=2),Q(0))
    def split_scores(left):
        right=(N-1)^left
        xs,ys=sorted(subs(left)),sorted(subs(right))
        lb,rb=[q[i] for i in bits(left)],[q[i] for i in bits(right)]
        weights=product_data(rb)[0]
        rn=product_data(lb)[1]
        tables=[normalized([f[x|y] for x in xs],lb) for y in ys]
        psi=Q(0)
        for t,table in zip(weights,tables):
            pow0=[v*w*w for v,w in zip(rn,table)]
            psi+=t*potential(pow0,rn,0)
        rows={a:sum(P[a|b] for b in ys) for a in xs}
        cols={b:sum(P[a|b] for a in xs) for b in ys}
        for j,a in enumerate(xs):
            if not a or not rows[a]:
                continue
            da=a.bit_count()
            ratio={}
            exact_sum=Q(0)
            for b in ys[1:]:
                v=P[a|b]
                if v:
                    q0=cols[b] if left<right else v/rows[a]
                    ratio[b]=q0*q0
                    exact_sum+=q0
            assert exact_sum<=1
            row_contraction(da,Q(1),{b:P[a|b] for b in ys},ratio,
                            [(w,t[j]) for w,t in zip(weights,tables)],u[a],True)
        return psi
    psi=potential(P,nu,1)
    S0=sum(p*root_bounds(nu[S]/p,3*S.bit_count())[1] for S,p in enumerate(P)
           if p and S.bit_count()>=2)
    assert S0<=20*psi<=(4096 if fair else 5600)*delta
    clip=sum(clip_value(w,s.bit_count(),nu[s]) for s,w in enumerate(P) if s and w)
    if fair:
        assert clip<=sum(clip_weight(s.bit_count(),0)*w for s,w in enumerate(P))<=19*delta
    assert clip<=25*delta
    base=47 if fair else 55
    assert H[1]<=(base+2+2/(2+NU)*loglo(1+sum(nu[1<<i] for i in range(n))))*delta
    if not delta:
        return
    # Four localized choices of paired and unpaired incidences.
    for mode in range(4):
        high=[(S,p) for S,p in enumerate(P) if p and S.bit_count()>=2]
        extra=[]
        for i in range(n):
            chosen=[]
            for S,p in high:
                if S>>i&1:
                    k=S.bit_count()
                    use=[False,True,(k+i)%2==0,k**4>1+sum(nu[1<<j] for j in range(n))][mode]
                    if use:
                        chosen.append((S,p/k))
                    else:
                        extra.append((p*2*LL*Q(k-1,k),Q(k)))
            row=sum((p for S,p in chosen),Q(0))
            for j in range(n):
                if j==i:
                    continue
                v=sum((p for S,p in chosen if S>>j&1),Q(0))
                if 0<v<nu[1<<j]*row:
                    extra.append((v,nu[1<<j]*row/v))
        assert H[1]<=base*delta+bounds(extra)[0]
    if all_splits and fair:
        total=Q(0)
        for left in range(1,N-1):
            right=(N-1)^left
            mixed=Q(0)
            for S,p in enumerate(P):
                if S&left and S&right and p:
                    a,b=(S&left).bit_count(),(S&right).bit_count()
                    k=a+b
                    factor=Q(15,16) if min(a,b)==1 else Q(1)
                    mixed+=factor*k*h[max(a,b)]*p*root_bounds(nu[S]/p,3*k)[1]
            total+=mixed
            target=split_scores(left)+split_scores(right)+root_bounds(4,3)[0]*J
            assert mixed<=root_bounds(Q(243,32),3)[0]*target
        assert total>=(N-2)*2*psi


def universal_tests():
    r=Random(18476)
    count=rows=0
    for t in range(256):
        f=[char(t,1<<x) for x in range(8)]
        for q in [[HALF]*3,[Q(1,2**102),1-Q(1,2**68),Q(2,7)]]:
            universal_case(f,q,t%19==0)
            if t%2==0 or t in (1,255):
                rows+=two_sample_case(f,q)
            count+=1
    for j in range(18):
        n=4+j%4
        q=[HALF]*n if j%2==0 else [r.choice((HALF,Q(1,5),Q(1,2**87),Q(6,7))) for i in range(n)]
        f=[r.choice((-1,1)) for _ in range(1<<n)]
        universal_case(f,q,n==4)
        if n==4 or j==5:
            rows+=two_sample_case(f,q)
        count+=1
    # Also test the variable exponent for rows with many selected labels.
    for j in (9,17,64,200):
        c=[Q(1,2**min(10,j)),Q(1,3),Q(-1,4),Q(1,7)]
        a=[v/4 for v in wht(c)]
        row_contraction(j,Q(1),{i:x*x for i,x in enumerate(a)},
                        {b:Q(1,16) for b in (1,2,3)},[(Q(1,4),v) for v in c],a[0],True)
    print(f"   {count} universal moments and localized profiles, {rows} two-input slice rows, clipping and power tests passed")



def parity_graph(columns,table,law=None):
    """Fair spectra on an incidence graph and on its first-visit path."""
    nv = len(table).bit_length()-1
    assert len(table)==1<<nv
    edges = [m + ((1<<nv) if m.bit_count()==1 else 0) for m in columns]
    adj = [[] for _ in range(nv+1)]
    for j,m in enumerate(edges):
        if m:
            a,b = list(bits(m))
            adj[a].append((b,j))
            adj[b].append((a,j))
    visited = set()
    path = []
    walk = []
    def visit(a,order):
        order.append(a)
        visited.add(a)
        for b,j in adj[a]:
            if b not in visited:
                walk.append(j)
                visit(b,order)
                walk.append(j)
    for i in range(nv+1):
        if i not in visited:
            component = []
            visit(i,component)
            path.extend((1<<x)|(1<<y) for x,y in zip(component,component[1:]))
    assert len(walk)==2*len(path)
    assert all(walk.count(i) in (0,2) for i in range(len(edges)))
    def cut(E,S):
        return sum(1<<j for j,T in enumerate(E) if (S&T).bit_count()%2)
    correspondence = {}
    for mask in range(1<<(nv+1)):
        a,b = cut(edges,mask),cut(path,mask)
        assert correspondence.setdefault(a,b)==b and b.bit_count()<=2*a.bit_count()
    assert len(correspondence)==len(set(correspondence.values()))==1<<len(path)
    def values(E):
        out=[0]
        for t in E:
            out += [x^t for x in out]
        return [table[j&((1<<nv)-1)] for j in out]
    f,g=values(edges),values(path)
    fo,go = wht(f),wht(g)
    assert all(fo[a]*len(g)==go[b]*len(f) for a,b in correspondence.items())
    assert all(not w for S,w in enumerate(fo) if S not in correspondence)
    if law is not None:
        data=profile(f,law)
        assert data[5][1]<=Q(133,4)*(sum(data[4])-1+data[3][0])
        delta_f=sum((s.bit_count()-1)*w*w for s,w in enumerate(fo) if s)
        delta_g=sum((s.bit_count()-1)*w*w for s,w in enumerate(go) if s)
        if all(128*sum(w*w for S,w in enumerate(fo) if S>>j&1)<len(f)**2 for j in range(len(law))):
            assert delta_g*len(f)**2<=(3+Q(2,127))*delta_f*len(g)**2
    return len(correspondence)


def graph_tests():
    r = Random(18475)
    count=cuts=0
    values = [0]+[1<<i for i in range(4)]+[(1<<i)|(1<<j) for i,j in combinations(range(4),2)]
    for A in combinations_with_replacement(values,4):
        # Exhaustive incidence patterns. The arbitrary outer map tests the
        # exact coefficient identity without a threshold assumption.
        table=[r.choice((-1,1)) for _ in range(16)]
        cuts += parity_graph(A,table)
        count += 1
    assert count==comb(len(values)+3,4)==1001
    for j in range(20):
        n = 5+j%4
        nv = 4+j%3
        columns=[(1<<i)|(1<<((i+1)%nv)) for i in range(nv)][:n]
        while len(columns)<n:
            columns.append(sum(1<<i for i in r.sample(range(nv),1+r.randrange(2))))
        weights=[r.randrange(-8,9) for _ in range(nv)]
        t=r.randrange(-5,6)
        table=[1 if sum(w*char(1<<i,x) for i,w in enumerate(weights))>=t else -1
               for x in range(1<<nv)]
        q=[r.choice((HALF,Q(1,9),Q(1,2**70),1-Q(1,2**55))) for _ in range(n)]
        cuts += parity_graph(columns,table,q)
    print(f"   {count} incidence patterns plus 20 biased parity thresholds, {cuts} distinct cut comparisons passed")


def symmetric_integer_wht(rows):
    # All coefficients for fair inputs grouped by mask size. The common
    # denominator is 2**n. Successive differences use no rounding.
    n = len(rows)-1
    values = rows[:]
    w = []
    for k in range(n+1):
        w.append(sum(comb(n-k,j)*a for j,a in enumerate(values)))
        values = [x-y for x,y in zip(values,values[1:])]
    assert sum(comb(n,k)*a*a for k,a in enumerate(w)) == (
            2**n*sum(comb(n,j)*x*x for j,x in enumerate(rows)))
    return w


def score_orbits():
    # 401 independent pairs with sign score sum_j X_(2j) X_(2j+1).
    n = 400
    h = symmetric_integer_wht([int(j==n//2) for j in range(n+1)])
    P = [Q(comb(n,j)*a*a,4**n) for j,a in enumerate(h)]
    rho = Q(comb(n,n//2),2**n)
    assert sum(P)==rho and P[0]
    w = symmetric_integer_wht([1 if 2*j<n+1 else -1 for j in range(n+2)])
    assert all(w[j+1]==2*h[j] for j in range(n+1))
    cells = [Q(comb(n+1,j)*a*a,4**(n+1)) for j,a in enumerate(w)]
    assert sum(cells)==1 and cells[0]==0
    D = sum(2*j*p for j,p in enumerate(cells))
    assert D==2*(n+1)*rho
    ent = bounds((p,Q(4**(n+1),a*a)) for a,p in zip(w,cells) if a)
    assert ent[1]<(4*LL+2+2*LL)*(D-1)
    print("   802-bit interacting threshold, exact fair spectrum by pairs passed")


def count_case(q,f,blocks,deep):
    n = len(q)
    mu,nu,u,P,D,H = profile(f,q)
    delta = sum(D)-1+P[0]
    assert H[1]<=(Q(41,4)+loglo(len(blocks)))*delta
    v = [nu[1<<i] for i in range(n)]
    ranks = [sum((v[j] for j in next(b for b in blocks if i in b) if i!=j),Q(0)) for i in range(n)]
    for k in range(2,n+1):
        assert (sum(a/(1+r/(10*k))**2 for a,r in zip(v,ranks))<=
                len(blocks)*(Q(5,2)*k+HALF))
    if deep and n<=5:
        reference_test(q,(mu,nu,u,P,D,H),ranks,1,len(blocks),True)
    for i,r in enumerate(ranks):
        a = abs(u[1<<i])
        assert a*a*(1+r/2)<=1 and a*a*r<=Q(32,27)
        if not D[i]:
            continue
        masks = [(s.bit_count(),p) for s,p in enumerate(P) if s>>i&1 and p]
        for rate in [Q(1),HALF,Q(1,7)]:
            pgf = sum(p*(1-rate)**(k-1) for k,p in masks)
            assert pgf*pgf*(1+rate*r/2)<=D[i]**2
            if not deep:
                continue
            # A direct refresh of only the other signs in this block.
            active = next(b for b in blocks if i in b)
            for x in range(1<<n):
                if x>>i&1:
                    continue
                law = [(1-rate)*int(x>>j&1)+rate*q[j] if j in active else Q(x>>j&1)
                       for j in range(n) if j!=i]
                prob = products([1-t for t in law],law)
                value = sum(p*y for p,y in zip(prob,difference(f,i)))
                assert value*value*(1+r*rate/2)<=1
        J = D[i]-P[1<<i]
        if J:
            W = sum(p/k for k,p in masks if k>1)
            charge = sum(p*2*(1-Q(1,k))*nhi(1+r/(10*k)) for k,p in masks if k>1)
            rank_model_test(r,r,W,J,charge)


def count_tests():
    checked = 0
    for n in range(1,6):
        for q in [[HALF]*n,[Q(1,2**131),Q(1,7),1-Q(1,2**93),Q(3,8),Q(7,11)][:n]]:
            for pattern in range(1<<n):   # last count fixed up to output negation
                orientation = (pattern*17+2)%(1<<n)
                f = [char(pattern,1<<(x^orientation).bit_count()) for x in range(1<<n)]
                count_case(q,f,[list(range(n))],n<=3 and pattern%3==0)
                checked += 1
    for n in [2,3,4]:
        for q in [[HALF]*(2*n),[Q(1,11),Q(3,5),Q(1,2**37),1-Q(1,2**56)]*2]:
            q = q[:2*n]
            blocks = [list(range(n)),list(range(n,2*n))]
            f = [1 if (((x^(x>>n))&((1<<n)-1)).bit_count()%3)==1 else -1
                 for x in range(1<<(2*n))]
            count_case(q,f,blocks,n<=3)
            checked += 1
    for n,t in [(320,HALF),(96,Q(1,2**34)),(120,Q(2,9))]:
        vals = [1 if j%7 in (0,1,3,5) else -1 for j in range(n+1)]
        v = 4*t*(1-t)
        u = orbit_transform(vals,t)
        P = [comb(n,k)*v**k*a*a for k,a in enumerate(u)]
        D = sum(p*k for k,p in enumerate(P))
        assert sum(P)==1
        H = bounds((p,1/(u[k]**2)) for k,p in enumerate(P) if k and p)
        assert H[1]<=Q(41,4)*(D-1+P[0])
        for a in [Q(1),HALF,Q(1,10)]:
            z = sum(p*k*(1-a)**(k-1) for k,p in enumerate(P) if k)
            assert z*z*(1+a*(n-1)*v/2)<=D*D
    print(f"   {checked} count and slice-dependent orientation tests, 3 oscillating count orbits passed")



def derivative_transform(g,q,vectors):
    # Dual-number butterfly, differentiating both stages of every linear map.
    a = [(Q(x),Q(0)) for x in g]
    for i,(p,d) in enumerate(zip(q,vectors)):
        bit = 1<<i
        for x in range(len(a)):
            if x&bit:
                continue
            u,du = a[x]
            v,dv = a[x+bit]
            a[x] = ((1-p)*u+p*v,(1-p)*du+p*dv+d*(v-u))
            a[x+bit] = ((u-v)/2,(du-dv)/2)
    return list(zip(*a))


@lru_cache(maxsize=1)
def precise_loge():
    # Needed when terms of order p**2 cancel down to order p**4.
    e=sum(Q(1,factorial(j)) for j in range(251))
    u=e+Q(2,factorial(251))
    return Q(log_bounds(e,1024)[0],UNIT),Q(log_bounds(u,1024)[1],UNIT)


def flow_nonnegative(log_terms,number):
    # The expression consists of natural logs plus a rational constant.
    lo,hi=(LL,LU)
    z=bounds(log_terms)[0]+number*(lo if number>=0 else hi)
    if z<0:
        if not number and log_identity(log_terms):
            return
        lo,hi=precise_loge()
        if bounds(log_terms,512)[0]+number*(lo if number>=0 else hi)<0:
            assert bounds(log_terms,1024)[0]+number*(lo if number>=0 else hi)>=0


def transfer_derivative(f,q,active):
    """Distinguish motion at the extreme permitted bias from motion in
    the interior. Compare the full dual butterfly to the sum of local
    Taylor remainders with both signs of one-bit fixation."""
    n=len(q)
    p=min(min(t,1-t) for t in q)
    m_top=1-2*p
    if not active:
        # Keep all bits strictly interior by allowing a larger bias.
        m_top=(1+m_top)/2
    z=(1-m_top)/(1+m_top)
    mu,nu,u,P,D,H=profile(f,q)
    delta=sum(D)-1+P[0]
    R=sum(P[1<<i] for i in range(n))
    W=1-P[0]-R
    J=sum(D)-R
    assert J-W==delta
    change=[]
    rates=[]
    total=Q(0)
    rel=[]
    for i,prob in enumerate(q):
        orient=1 if prob<=HALF else -1
        m=orient*(1-2*prob)
        v=nu[1<<i]
        assert v==1-m*m
        on=(m==m_top)
        assert on==bool(active>>i&1)
        beta=1+m if on else 2*m
        change.append(orient*beta/2)
        rel.append(2*m*beta/v)
        wp=(1-m+beta)/2
        a,b=wp*v/(1-m)**2,(1-wp)*v/(1+m)**2
        assert a>=0 and b>=0 and a+b==1+rel[-1]
        assert a*(1-m)-b*(1+m)==beta
        assert a*(1-m)**2+b*(1+m)**2==v
        if not on:
            assert wp*(1-m)-(1-wp)*(1+m)==0
            assert wp*(1-m)**2+(1-wp)*(1+m)**2==v
        else:
            assert wp==1 and (1-m)**2==v*z
        rates.append((a,b) if orient>0 else (b,a))
        total+=a+b
    base,du=derivative_transform(f,q,change)
    assert list(base)==u
    direct_log,formula_log=[],[]
    direct_number=formula_number=Q(0)
    derivative_P=[]
    for S,w in enumerate(P):
        dv=sum((rel[i] for i in bits(S)),Q(0))
        dp=dv*w+2*nu[S]*u[S]*du[S]
        if not w:
            assert not dp
        loss=total*w-dp
        derivative_P.append(loss)
        if w and S:
            direct_log.append((loss,nu[S]/w))
            direct_number+=dp-dv*w
    for i,(l0,l1) in enumerate(rates):
        bit=1<<i
        for sign,rate in enumerate((l0,l1)):
            if not rate:
                continue
            cut=normalized([f[(x&~bit)|sign*bit] for x in range(len(f))],q)
            for B,a in enumerate(u):
                if B&bit:
                    assert not cut[B]
                    continue
                b=cut[B]
                assert b-a==2*(q[i]-sign)*u[B|bit]
                wc=nu[B]*b*b
                derivative_P[B]-=rate*wc
                if B and b:
                    direct_log.append((-rate*wc,1/(b*b)))
                    formula_log.append((-rate*wc,1/(b*b)))
                if B and a:
                    formula_log.append((rate*nu[B]*a*(2*b-a),1/(a*a)))
                    formula_number-=2*rate*nu[B]*a*(b-a)
        for S in range(len(f)):
            if S&bit and P[S]:
                formula_log.append((P[S],nu[S]/P[S]))
    for S,w in enumerate(P):
        assert derivative_P[S]==S.bit_count()*w-sum(P[S|1<<j] for j in range(n) if not S>>j&1)
    assert sum(derivative_P[1:])==R
    assert sum(S.bit_count()*w for S,w in enumerate(derivative_P))==sum(D)
    assert sum((S.bit_count()-1)*w for S,w in enumerate(derivative_P) if S)==J
    assert direct_number==formula_number
    assert log_identity(direct_log+[(-c,x) for c,x in formula_log])
    T=[]
    F=[]
    for S,w in enumerate(P):
        if not S or not w:
            continue
        F.append((w,nu[S]/w))
        if S.bit_count()==1:
            T.append((w,nu[S]/w))
            continue
        for i in bits(S):
            pred=P[S^(1<<i)]
            T.append((w,nu[1<<i]*(w+pred)/w))
            if pred:
                T.append((pred,1+w/pred))
    for A in (Q(1,8),Q(2,5),Q(5)):
        flow_nonnegative(F+[(-c,x) for c,x in T]+
             [((A+1)*(R+W),1+A),(-A*(R+W)-R,A)],-R)
    flow_nonnegative(T+[(-w,x) for w,x in formula_log],
                     (2+2*z/9)*J-formula_number)
    return delta


def and_limit_tests():
    for t in (2,4,12,100,323):
        p,q=1-Q(1,1<<t),1-Q(1,1<<(t+3))
        v,w=4*p*(1-p),4*q*(1-q)
        f=[1,-1,-1,-1]
        _,nu,u,P,D,H=profile(f,[1-p,1-q])
        delta=sum(D)-1+P[0]
        assert P[1:]==[v*q*q,w*p*p,v*w/4] and delta==P[3]
        assert H[1]<=Q(35,4)*delta
        terms=[(P[j],nu[j]/P[j]) for j in (1,2,3)]
        assert log_identity(terms+[(-2*delta,2),(-2*p*delta/(1-p),1/p),(-2*q*delta/(1-q),1/q)])
        H=bounds(terms,guard=2*t+64)
        assert H[0]>=delta*(2+2*precise_loge()[1]*(p+q))
        assert H[1]<=delta*(2+4*precise_loge()[0])
        transfer_derivative(f,[1-p,1-q],2)
    print("   two-input AND lower limit 2 + 4/ln(2), skew through probability 2^-326 passed")



def transfer_endpoints(f,q):
    mu,nu,u,P,D,H = profile(f,q)
    n = len(q)
    retain = [2*min(t,1-t) for t in q]
    mixture = products([1-t for t in retain],retain)
    law = [Q(0)]*len(f)
    endH = endD = Q(0)
    for A,prob in enumerate(mixture):
        if not prob:
            continue
        common = sum(1<<j for j in range(n) if q[j]>HALF and not (A>>j&1))
        idx = [j for j in range(n) if A>>j&1]
        masks = [sum(1<<idx[j] for j in bits(x)) for x in range(1<<len(idx))]
        part = [f[common|x] for x in masks]
        W,I,ent = uniform(part)
        assert I>=1-Q(W[0]**2,len(part)**2)
        for B,x in zip(masks,W):
            law[B] += prob*Q(x*x,len(part)**2)
        endH += prob*(ent[0]-ell(Q(W[0],len(part)))[1])
        endD += prob*(I-1+Q(W[0]**2,len(part)**2))
    thin = P[:]
    for i,t in enumerate(q):
        bit = 1<<i
        a = HALF/max(t,1-t)
        for S in range(len(P)):
            if S&bit:
                thin[S^bit] += (1-a)*thin[S]
                thin[S] *= a
    assert sum(law)==1 and law==thin
    delta = sum(D)-1+P[0]
    assert sum((S.bit_count()-1)*v for S,v in enumerate(law) if S)==endD<=delta
    for i in range(n):
        local = lambda vals: sum((1-Q(1,S.bit_count()))*p for S,p in enumerate(vals) if S>>i&1)
        assert local(law)<=local(P)
    assert 4*endD>=delta
    assert H[1]<=Q(77,8)*delta
    # Compute the largest fair ratio over all restrictions for small cubes.
    if n<=4:
        fair=Q(15,2)
        for mask in range(1<<n):
            for x in subs(((1<<n)-1)^mask):
                a=[f[y|x] for y in sorted(subs(mask))]
                W,I,ent=uniform(a)
                mass=Q(W[0]**2,len(a)**2)
                if I-1+mass:
                    fair=max(fair,(ent[0]-ell(Q(W[0],len(a)))[1])/(I-1+mass))
        assert H[1]<=(fair+Q(17,8))*delta


def fair_split(f,mask):
    N = len(f)
    n = N.bit_length()-1
    mu,nu,u,P,D,H = profile(f,[HALF]*n)
    left,right = mask,(N-1)^mask
    cross = [(S,t) for S,t in enumerate(P) if S&left and S&right]
    z = sum((t for _,t in cross),Q(0))
    a,b = [sum(t for S,t in enumerate(P) if S&A) for A in [left,right]]
    assert a*b<=4*z
    local = target = target_hi = marginal = marginal_hi = Q(0)
    for A,T in ((left,right),(right,left)):
        xset = list(subs(A))
        yset = list(subs(T))
        pp = [sum(P[S+v] for v in yset) for S in xset]
        for S,p in zip(xset,pp):
            if not S or not p:
                continue
            vals = []
            for v in yset:
                c = Q(sum(f[x+v]*char(x,S) for x in xset),len(xset))
                vals.append(c*c)
            assert sum(vals)/len(vals)==p
            h = bounds((t/len(vals),1/t) for t in vals if t)
            m = bounds([(p,1/p)])
            d = sum(v.bit_count()*P[S+v] for v in yset)
            if d:
                assert m[1]-h[0] <= 2*LL*d
            else:
                assert min(vals)==max(vals)==p
            marginal += m[0]
            marginal_hi += m[1]
            target += h[0]
            target_hi += h[1]
            local += (S.bit_count()-1)*p
    delta = sum(D)-1+P[0]
    assert local+z==delta
    if z:
        assert H[1]<=marginal+(2*LL+2)*z
        assert H[1]<=target+(4*LL+2)*z+2*LL*sum((S.bit_count()-1)*t for S,t in cross)
    else:
        assert H[0]<=target_hi and target<=H[1] and marginal<=H[1]<=marginal_hi


def transfer_tests():
    rng.seed(18424)
    count = split = 0
    for n in range(1,4):
        for truth in range(1<<(1<<n)):
            f = [char(truth,1<<x) for x in range(1<<n)]
            laws = [[Q(1,2**143),1-Q(1,2**143),Q(3,8)][:n],
                    [Q(1,9) if i%2 else Q(8,9) for i in range(n)]]
            for q in laws:
                p = min(min(x,1-x) for x in q)
                active = sum(1<<i for i,t in enumerate(q) if min(t,1-t)==p)
                transfer_derivative(f,q,active)
                transfer_endpoints(f,q)
                count += 1
            if n>1:
                for t in range(1,1<<(n-1)):
                    fair_split(f,t)
                    split += 1
    for j in range(25):
        n = 4+j%4
        low = [Q(1,2**106),Q(1,11),Q(2,7),Q(1,3),Q(4,9)][j%5]
        q = [low if i<n//2 else 1-low if i<n-1 else HALF for i in range(n)]
        A = (1<<(n//2))-1
        if j%2:
            f = [rng.choice([1,-1]) for x in range(1<<n)]
        else:
            terms = [(rng.randrange(-5,6),1<<i|1<<l) for i in bits(A)
                     for l in bits(((1<<n)-1)^A)]
            f = [1 if sum(w*char(B,x) for w,B in terms)>0 else -1 for x in range(1<<n)]
            table = profile(f,q)
            assert table[5][1] <= (6*LL+2+Q(17,8))*(sum(table[4])-1+table[3][0])
        transfer_derivative(f,q,(1<<(n-1))-1)
        transfer_endpoints(f,q)
        fair_split(f,A)
        split += 1
        count += 1
    print(f"   {count} exact restriction derivatives and fair endpoints, {split} two-block entropy splits passed")




def adaptive_program(q,paired):
    # Each cell queries a selector, then reads groups in opposite orders
    # according to its answer. The routes merge at the next cell.
    n = len(q)
    N = 1<<n
    mu,nu = product_data(q)
    nodes = []
    def new(mask,a,b,choice):
        base = list(bits(mask))
        test = [char(mask,x) for x in range(N)]
        if len(base)==2 and choice%3:
            test = [1 if (x&mask)==(mask if choice%2 else 0) else -1 for x in range(N)]
        col = normalized(test,q)
        h = sum(mu[x] for x in range(N) if test[x]==1)
        assert 0<h<1
        table = [(a if test[x]==1 else b)["truth"][x] for x in range(N)]
        dif = [Q(t-u,2) for t,u in zip(a["truth"],b["truth"])]
        var = 4*h*(1-h)
        dtest = sum(s.bit_count()*nu[s]*x*x for s,x in enumerate(col))
        node = dict(R=mask,child={1:a,-1:b},prob={1:h,-1:1-h},test=test,tc=col,
                    dc=normalized(dif,q),sigma=sum(w*x*x for w,x in zip(mu,dif)),
                    var=var,dtest=dtest,truth=table,coeff=normalized(table,q),pi=Q(0),
                    seen=set())
        nodes.append(node)
        return node
    end = [dict(R=0,truth=[t]*N,coeff=normalized([t]*N,q)) for t in (1,-1)]
    tail = end
    for cell in (1,0):
        s = 1<<(3*cell)
        a,b = s<<1,s<<2
        if paired and cell:
            a |= 1<<6
        after = {}
        for route,(left,right) in enumerate(((a,b),(b,a))):
            last = [new(right,tail[j],tail[1-j],cell+route+j) for j in (0,1)]
            for j in (0,1):
                after[route,j] = new(left,last[j],last[1-(j*route)],cell+j+1)
        tail = [new(s,after[0,j],after[1,j],j) for j in (0,1)]
    root = tail[0]
    f = root["truth"]
    _,_,U,P,D,H = profile(f,q)
    delta = sum(D)-1+P[0]
    J = sum(D)-sum(P[1<<i] for i in range(n))
    shift = [round(u) if i.bit_count()==1 else 0 for i,u in enumerate(U)]
    visits = []
    for x,p in enumerate(mu):
        obj = root
        old = 0
        path = []
        while obj["R"]:
            assert not old&obj["R"]
            assert all(not c or not old&S for S,c in enumerate(obj["coeff"]))
            obj["pi"] += p
            obj["seen"].add(tuple(a["R"] for a in path))
            path.append(obj)
            old |= obj["R"]
            obj = obj["child"][obj["test"][x]]
        assert obj["truth"][x]==f[x] and old==N-1
        visits.append(path+[obj])
    assert any(len(obj["seen"])>1 for obj in nodes)
    width = max(len({id(t[k]) for t in visits}) for k in range(len(visits[0])-1))
    Db = sum(a["pi"]*a["sigma"]*a["var"] for a in nodes)
    assert sum(D)==sum(a["pi"]*a["sigma"]*a["dtest"] for a in nodes)
    E = Db-1+P[0]
    assert 0<=E<=delta and H[1]<=(17*width+30)*delta
    energies,terminal,center = Q(0),Q(0),Q(0)
    width_seen = count = 0
    missed = []
    def cost(a,x):
        if a and x and abs(x)!=1:
            missed.append((a*x*x,1/(x*x)))
    for S in range(N):
        grouped = {}
        for prob,path in zip(mu,visits):
            vals = []
            for node in path:
                y = node["coeff"][S]
                vals.append(y)
                if (S&node["R"]) or not node["R"]:
                    break
            key = tuple(vals)
            grouped[key] = grouped.get(key,Q(0))+prob
            if S and S&node["R"]==S:
                cost(-nu[S]*prob,y-shift[S])
            if S:
                center += prob*nu[S]*(y-shift[S])**2
            terminal += prob*nu[S]*y*y
            energies += prob*nu[S]*(y-U[S])**2
        if S:
            cost(nu[S],U[S]-shift[S])
        if len(grouped)>1:
            masks = [(t,list(z)) for z,t in grouped.items()]
            width_seen = max(width_seen,martingale(masks,check=S.bit_count()<=1))
            count += 1
    assert width_seen<=width and terminal==1+Db and energies==Db
    assert center==E+sum(nu[S]*(x-shift[S])**2 for S,x in enumerate(U) if S)
    assert center<=E+3*delta
    for node in nodes:
        if not node["pi"]:
            continue
        R = node["R"]
        for S in subs((N-1)^R):
            x = node["coeff"][S]-shift[S]
            d = node["dc"][S]
            assert x==sum(node["prob"][b]*(a["coeff"][S]-shift[S]) for b,a in node["child"].items())
            for A in subs(R):
                if A:
                    assert node["coeff"][S|A]==d*node["tc"][A]
            if S:
                wt = nu[S]*node["pi"]
                cost(-wt,x)
                for b,a in node["child"].items():
                    cost(wt*node["prob"][b],a["coeff"][S]-shift[S])
                for A in subs(R):
                    if A:
                        cost(-wt*nu[A],node["coeff"][S|A])
    assert log_identity(missed)
    return count


def adaptive_program_tests():
    count = 0
    for paired in (False,True):
        n = 6+paired
        for q in [[HALF]*n,[Q(1,2**61),Q(2,7),HALF,Q(3,8),1-Q(1,2**54),Q(2,17),Q(3,11)][:n]]:
            count += adaptive_program(q,paired)
    print(f"   4 merging programs with different query orders, {count} nontrivial stopped mask processes passed")




def word_case(n,program,bit_only):
    # Nodes (scope, truth table, positive and negative targets) in reverse
    # topological order. -1 and -2 are the two terminal signs.
    N = 1<<n
    nodes = list(reversed(range(len(program))))
    signs = {-1:Q(1),-2:Q(-1)}
    choices,coef,rate,var,read,active = {},{},{},{},[0]*n,{}
    possible = {-1:0,-2:0}
    for v,(R,fn,a,b) in enumerate(program):
        assert a<v and b<v and not (R&(possible[a]|possible[b]))
        possible[v] = R|possible[a]|possible[b]
        choices[v] = (a,b)
        assert not bit_only or R.bit_count()==1
        for i in bits(R):
            read[i] += 1
        c = dict((B,Q(val,N)) for B,val in enumerate(wht(fn)) if val or not B)
        assert set(c).issubset(set(subs(R)))
        coef[v] = c
        rate[v] = (1+c[0])/2
        var[v] = 4*rate[v]*(1-rate[v])
        assert all(abs(z).numerator==1 for B,z in c.items() if B and z)
        active[v] = {B for B in c if B}
        kap = root_bounds(var[v]**13,9)[0]
        if var[v]:
            t = min(rate[v],1-rate[v])
            assert sum(z*z*Q(1,3**B.bit_count()) for B,z in c.items() if B)<=4*root_bounds(t**3)[0]
        for j in range(1,n+1):
            wt = sum(z*z for B,z in c.items() if B.bit_count()==j)
            assert wt<=root_bounds(2)[0]*3**j*kap
    r = max(read)
    root = nodes[0]
    def run(x):
        v = root
        visits = []
        while v>=0:
            visits.append(v)
            v = choices[v][int(program[v][1][x]<0)]
        return signs[v],visits
    trials = [run(x) for x in range(N)]
    f = [y for y,_ in trials]
    law = [HALF]*n
    mu,nu,u,P,D,H = profile(f,law)
    delta = sum(D)-1+P[0]
    def means(output):
        a = dict(output)
        for v in reversed(nodes):
            if v not in a:
                l,h = choices[v]
                a[v] = rate[v]*a[l]+(1-rate[v])*a[h]
        return a
    av = means(signs)
    # List all tagged words without counting unused path choices separately.
    def forward():
        reach = {v:{} for v in nodes+[-1,-2]}
        reach[root][()] = Q(1)
        for v in nodes:
            for seq,x in reach[v].items():
                if not x:
                    continue
                for B,t in coef[v].items():
                    key = seq+((v,B),) if B else seq
                    for a,sign in zip(choices[v],[1,-1]):
                        y = (sign*t+int(not B))/2
                        if y:
                            put_mass(reach[a],key,x*y)
        return reach
    reach = forward()
    pi = {v:reach[v].get((),Q(0)) for v in nodes}
    testCost = Q(0)
    for v in nodes:
        truth = [Q(int(v in path)) for _,path in trials]
        eps = sum(truth)/N
        assert eps==pi[v]
        co = normalized(truth,law)
        grouped = [Q(0)]*N
        for seq,t in reach[v].items():
            S = sum(B for _,B in seq)
            assert S.bit_count()==sum(B.bit_count() for _,B in seq)
            grouped[S] += t
        assert grouped==co
        a,b = choices[v]
        def output(y,x):
            while y>=0:
                y=choices[y][int(program[y][1][x]<0)]
            return signs[y]
        sigma = Q(sum(output(a,x)!=output(b,x) for x in range(N)),N)
        testCost += pi[v]*sigma*sum(z*z*2*(abs(z).denominator.bit_length()-1)
                                    for B,z in coef[v].items() if B in active[v])
    G = 54 if bit_only else 1170
    def exponent(seq):
        return sum(2*(abs(coef[v][B]).denominator.bit_length()-1)
                   for v,B in seq if B in active[v])
    def power(x,seq):
        return positive_root(abs(x)**14/2**(2*exponent(seq)),9)
    def gini(values,sink,eps,ewords):
        assert eps==values[root]
        slopes = {}
        for v in nodes:
            l,r1 = choices[v]
            slopes[v] = Q(0) if v in sink else (values[l]-values[r1])/2
        total = sum(positive_root((pi[v]*var[v])**13*abs(slopes[v])**14,9) for v in nodes)
        coeff=4 if bit_only else root_bounds(4**4*6**5,9)[0]+6*root_bounds(16,3)[0]
        assert total<=(coeff/(1-root_bounds(HALF,9)[0]))*root_bounds(eps**13,9)[0]
        for v in nodes:
            assert pi[v]*var[v]*abs(slopes[v])<=2*pi[v]*values[v]<=2*eps
        for b in [HALF,Q(1,4),Q(1,8),Q(1,64),Q(1,256)]:
            first = sum(pi[v]**2*var[v]*abs(slopes[v]) for v in nodes if values[v]>=b)
            second = sum(pi[v]*var[v]*slopes[v]**2 for v in nodes if max(values[v],abs(slopes[v]))<=b)
            assert first<=2*eps*eps/b and second<=6*b*eps
        for k in range(n+1):
            t = sum(power(x,seq) for seq,x in ewords.items() if x and sum(B.bit_count() for _,B in seq)==k)
            assert t<=G**k*root_bounds(eps**13,9)[0]
    for v in nodes:
        gini(means({-1:Q(0),-2:Q(0),v:Q(1)}),{v},pi[v],reach[v])
    for t in signs:
        gini(means({a:Q(a==t) for a in signs}),set(),reach[t].get((),Q(0)),reach[t])
    terms = {}
    for t in signs:
        for seq,x in reach[t].items():
            put_mass(terms,seq,signs[t]*x)
    from_last = {():av[root]}
    for v in nodes:
        a,b = choices[v]
        d = (av[a]-av[b])/2
        for seq,x in reach[v].items():
            for B,t in coef[v].items():
                if B:
                    put_mass(from_last,seq+((v,B),),x*d*t)
    assert {k:x for k,x in terms.items() if x}=={k:x for k,x in from_last.items() if x}
    raw,imag,deriv = [[Q(0)]*N for _ in range(3)]
    count,inc = Counter(),Counter()
    for seq,x in terms.items():
        if not x:
            continue
        S = sum(B for _,B in seq)
        assert all(a>b for (a,_),(b,_) in zip(seq,seq[1:]))
        raw[S] += x
        imag[S] += (-1)**(exponent(seq)//2)*x
        deriv[S] -= exponent(seq)*x/7
        count[S] += 1
    assert raw==u and sum(x*x for x in imag)==1 and raw[0]==imag[0]
    assert sum(x*y for x,y in zip(raw,deriv))==-testCost/7
    assert all(c<=r**s.bit_count() for s,c in count.items())
    # Upper bound at complex real part one via the triangle inequality.
    mag=[Q(0)]*N
    power_sum=Counter()
    for seq,val in terms.items():
        if val and seq:
            S=sum(B for v,B in seq)
            mag[S]+=abs(val)*positive_root(Q(1,2**exponent(seq)),7)
            power_sum[S.bit_count()]+=power(val,seq)
    assert all(v<=sum(D)*G**(k-1) for k,v in power_sum.items())
    # Singletons at the first boundary have a direct D_i estimate.
    assert all(mag[1<<i]<=D[i] for i in range(n))
    weight=1/(2*G*root_bounds(r**10,9)[0])
    tot=sum(weight**(S.bit_count()-1)*positive_root(t**14,9)
            for S,t in enumerate(mag) if S and t)
    assert tot<=2*sum(D)
    C=0 if bit_only else 13
    main=42 if bit_only else 62
    alt=36 if bit_only else 55
    assert H[1]<=(C+min(main+5*loglo(r),alt+4*loglo(r)+4*loglo(8+loglo(r))))*delta
    return sum(count.values()),len(nodes)+2


def word_tests():
    terms=cases=mart=0
    for it in range(9):
        n = 6 if it<6 else 8
        tables = []
        def gate(R,a,b,choice):
            if not (R&(R-1)) or choice%4==0:
                fn = [char(R,x) for x in range(1<<n)]
            else:
                fn = [1 if (x&R)==(R if choice%2 else 0) else -1 for x in range(1<<n)]
            tables.append((R,fn,a,b))
            return len(tables)-1
        if it<6:
            # Paths split into two incompatible orders, then coalesce.
            last = [gate(32,-1,-2,0),gate(32,-2,-1,0)]
            if it in (2,4):
                last[1]=-1
            right = [gate(16,last[j],last[(j+1)%2],0) for j in range(2)]
            if it==5:
                right[1]=gate(16,last[0],last[0],0)
            mids=[]
            for j in range(2):
                k=1<< (1+j)
                t=1<< (2-j)
                end1=gate(8,right[j],right[(j+1)%2],0)
                end2=gate(8,right[1-j],-1 if it%3==0 else right[1],0)
                left=gate(t,end1,end2,0)
                other=gate(t,right[1-j] if it%2 else end1,end1,0)
                mids.append(gate(k,left,other,0))
            gate(1,mids[0],mids[1],0)
        else:
            u=gate(128,-1,-2,1)
            v=gate(128,-1,-1,0)
            a=gate(64,u,v,1)
            b=gate(64,u,u,1)
            if it==6:
                gate(31,a,b,1)
            elif it==7:
                t=gate(62,a,b,3)
                w=gate(62,u,a,2)
                gate(1,t,w,0)
            else:
                t=gate(56,a,u,2)
                w=gate(28,a,b,1)
                gate(3,t,w,1)
        m,r = word_case(n,tables,it<6)
        terms+=m
        mart+=r
        cases+=1
    print(f"   {cases} read-bounded graphs, {mart} martingale estimates, {terms} full coefficient words passed")




def repeated_program_test():
    # A query may use fresh and previously queried bits simultaneously.
    # Compile by caching at entry intersections; known answers are forwarded.
    rng.seed(18425)
    tested = clones = 0
    for case in range(18):
        n = 5+case%3
        N = 1<<n
        src = []
        def gate(R,a,b):
            vals = {x:rng.choice([1,-1]) for x in subs(R)}
            if R.bit_count()==1:
                vals={0:1,R:-1}
            src.append((R,a,b,[vals[x&R] for x in range(N)]))
            return len(src)-1
        tail = [-1,-2]
        for j in range(5+case%4):
            prev=tail
            tail=[]
            for branch in range(2):
                size = 1 if case%2==0 else rng.choice([1,2,3])
                R=sum(1<<l for l in rng.sample(range(n),size))
                tail.append(gate(R,prev[branch],rng.choice(prev)))
        root=tail[0]
        after={-1:0,-2:0}
        for v,(R,a,b,_) in enumerate(src):
            after[v]=R|after[a]|after[b]
        before={v:0 for v in after}
        for v in reversed(range(len(src))):
            R,a,b,_=src[v]
            for w in (a,b):
                before[w]|=before[v]|R
        front={v:after[v]&before[v] for v in after}
        width=max(x.bit_count() for x in front.values())
        r=max(sum(int(bool(R>>i&1)) for R,_,_,_ in src) for i in range(n))
        dst=[]
        def emit(R,g,a,b):
            dst.append((R,a,b,g))
            return len(dst)-1
        @lru_cache(maxsize=None)
        def compile_node(v,known,x):
            if v<0:
                return v
            R,a,b,fn=src[v]
            assert x&known==x and known&front[v]==known
            save=R & ~known & (after[a]|after[b])
            assert save.bit_count()<=2*width
            def descend(k,pattern):
                fresh=save&~k
                if fresh:
                    bit=fresh&-fresh
                    return emit(bit,[char(bit,y) for y in range(N)],
                                descend(k|bit,pattern),descend(k|bit,pattern|bit))
                new=R&~k
                assert not new&(after[a]|after[b])
                def child(w):
                    return compile_node(w,k&front[w],pattern&front[w])
                if not new:
                    return child(a if fn[pattern]>0 else b)
                return emit(new,[fn[(y&new)|pattern] for y in range(N)],child(a),child(b))
            return descend(known,x)
        target=compile_node(root,0,0)
        masks={-1:0,-2:0}
        for i,(R,a,b,_) in enumerate(dst):
            assert not R&(masks[a]|masks[b])
            masks[i]=R|masks[a]|masks[b]
        assert max(sum(int(bool(R>>i&1)) for R,_,_,_ in dst)
                   for i in range(n))<=r*(3 if case%2==0 else 12)**width
        def evalprog(graph,start,x):
            v=start
            while v>=0:
                R,a,b,g=graph[v]
                v=a if g[x]==1 else b
            return v
        assert all(evalprog(src,root,x)==evalprog(dst,target,x) for x in range(N))
        tested+=N
        clones+=len(dst)
    print(f"   18 programs with repeated inputs, {clones} compiled nodes, {tested} input comparisons passed")





def predictor_constants():
    # Rectangle capacity, marked-leaf volume, and two tails.
    assert 2*4*6==48 and 1+2*30==61 and 48+61==109
    assert 32*EU/(27*24*(1-Q(4,9)))<Q(1,4)
    assert Q(2,3)/4==Q(1,6)
    assert 4*(3*32+1)==388
    x=Q(1,128)
    for d,B,C,target,list_price in [(2,48,Q(1),14,4),(4,109,Q(3,2),Q(41,2),3)]:
        upper=(3-2*x*nlo(x)/(1-x)+nhi(B/(1-x)+Q(1,6))+
               d*(1+nhi(C))+(1+nhi(3)+Q(2,3))/4)
        assert upper<target*NL and Q(59,5)<target
        assert nhi(Q(B+4,B))<NL
        assert nhi(Q(B+388,B))+LU/32<list_price*NL
    assert Q(1,8)/(1-Q(1,8))==Q(1,7)
    assert Q(5,8)>exp_bounds(-HALF)[1] and exp_bounds(HALF)[1]<2
    assert (4+Q(1,4))/7==Q(17,28)
    assert DOUBLE_G*root_bounds(2)[1]<2**8 and 2*(1+root_bounds(4,8)[1])<5
    print("   signed-formula prices: fair constants 14 and 20.5, read coefficients 4.25 and 6.25, exponential deletion certified")


@lru_cache(maxsize=6000)
def path_exponential(x):
    return exp_bounds(Q(x))


@lru_cache(maxsize=8000)
def erase_pair(x,y,k):
    # Compare losses at a single nonempty T, including a zero partner
    # or cancellation on one side of the literal restriction.
    if not y:
        return
    p,q=x*x,y*y
    kin=k-1
    t=Q(1,8*kin)
    sign1,sign2=(x+y)**2,(x-y)**2
    lower=(root_bounds(sign1**(8*kin-1),8*kin)[0]+
           root_bounds(sign2**(8*kin-1),8*kin)[0])/2
    part=root_bounds(p**(8*kin-1),8*kin)[1]
    add=q*root_bounds(1/(p+q),8*kin)[1]*path_exponential(-4*t)[1]
    assert lower>=part+add
    diff=k*root_bounds(q**(8*k-1),8*k)[1]+kin*(part-lower)
    assert diff<=q*path_exponential(HALF)[0]*root_bounds((p+q)/q,8)[0]
    terms=[(q,q)]
    if p:
        terms.append((p,p))
    for a in (sign1,sign2):
        if a:
            terms.append((-a/2,a))
    assert -bounds(terms)[0]<=q*(3*LL+loglo(p/q+Q(1,6)))


def predictor_case(forms,n,kind="single",h=1,trial=0,heavy=False):
    """Trace real edges and independently build all ordered-pair rectangles.
    Costs are reconstructed from T alone, without inspecting the removed bit's
    Fourier coefficient until after the candidate list has been assembled."""
    N=1<<n
    table,scope,children,leaf,sibling,parent,op,rank,component=[],[],[],{}, {},{},{},{},{}
    m=1
    literal=True
    def build(t,c):
        nonlocal literal,m
        if not isinstance(t,tuple):
            v=len(table)
            component[v]=c
            if isinstance(t,int):
                i=abs(t)-1
                scope.append(1<<i)
                table.append([char(1<<i,x)*(1 if t>0 else -1) for x in range(N)])
                rank[v,i]=(Q(0),Q(0))
            else:
                literal=False
                labels=t["labels"]
                scope.append(sum(1<<i for i in labels))
                table.append(t["table"])
                m=max(m,len(t["orders"]))
                _,rr=rank_intervals([HALF]*len(labels),[[labels.index(i) for i in w]
                                                          for w in t["orders"]])
                for i,z in zip(labels,rr):
                    rank[v,i]=z
            leaf[v]=tuple(bits(scope[v]))
            children.append(())
            return v
        a,b=build(t[1],c),build(t[2],c)
        v=len(table)
        op[v]=t[0]
        scope.append(scope[a]|scope[b])
        children.append((a,b))
        table.append([(max if op[v]==1 else min)(x,y) for x,y in zip(table[a],table[b])])
        for z,w in ((a,b),(b,a)):
            sibling[z]=w
            parent[z]=v
        return v
    roots=[build(t,c) for c,t in enumerate(forms)]
    if kind=="single":
        assert len(roots)==1
    success=[Q(table[v].count(1),N) for v in roots]
    r=max(sum(i in names for names in leaf.values()) for i in range(n))
    d,B,C=(2,48,Q(1)) if literal else (4,109,Q(3,2))
    E0=32*r*(r+h-1)
    K=[sum(success[:c],Q(0))/E0 for c in range(len(forms))]
    p={v:Q(table[v].count(op[u]),N) for v,u in parent.items()}
    tab=[char(1+(trial%(2**len(forms)-1)),x) for x in range(1<<len(forms))]
    if kind=="first":
        tab=[(-1)**((j+3)*(trial+11)//5) for j in range(len(tab))]
    answer=[]
    for x in range(N):
        winners=[j for j,v in enumerate(roots) if table[v][x]>0]
        ids=winners[:h] if kind=="first" else winners
        answer.append(table[roots[0]][x] if kind=="single" else tab[sum(1<<j for j in ids)])
    W=wht(answer)
    P=[Q(w*w,N*N) for w in W]
    D=sum(S.bit_count()*w for S,w in enumerate(P))
    Delta=D-1+P[0]
    J=D-sum(P[1<<i] for i in range(n))
    Hp=bounds((w,1/w) for w in P[1:] if w)
    beta=B*r*r*m*m
    add=Q(0)
    if kind=="combination":
        beta+=4*m*m*r*r
        add=1+loglo(max(1,Q(len(roots),r*r)))
    if kind=="first":
        beta=(B+388)*r*(r+h-1)*m*m
        add=(4 if literal else 3)+loglo(Q(r+h-1,r))
    cap=Q(14 if literal else Q(41,2))+(d+Q(9,4))*loglo(r)+2*loglo(m)+add
    assert Hp[1]<=cap*Delta and 0<=J<=2*Delta
    qlaw=[(Q(1,2**81),Q(3,8),1-Q(1,2**102),Q(1,7),HALF)[i%5] for i in range(n)]
    data=profile(answer,qlaw)
    prod_delta=sum(data[4])-1+data[3][0]
    assert data[5][1]<=(cap+Q(17,8))*prod_delta

    def trace(v,x,y):
        assert table[v][x]!=table[v][y]
        while children[v]:
            v=next(u for u in children[v] if table[u][x]!=table[u][y])
        return v
    a=Counter()
    rectangles=edges=0
    for v in range(len(table)):
        yes={x for x in range(N) if table[v][x]==1}
        no=set(range(N))-yes
        rect={}
        def separate(t,U,V):
            if t in leaf:
                rect[t]=(U,V)
                return
            l,w=children[t]
            if op[t]==1:
                yes0={x for x in U if table[l][x]==1}
                separate(l,yes0,V)
                separate(w,U-yes0,V)
            else:
                no0={x for x in V if table[l][x]==-1}
                separate(l,U,no0)
                separate(w,U,V-no0)
        separate(v,yes,no)
        assert sum(len(u)*len(v0) for u,v0 in rect.values())==len(yes)*len(no)
        if n<=5:
            assert all(trace(v,x,y)==l for l,(us,vs) in rect.items() for x in us for y in vs)
        rectangles+=len(rect)
        for i in bits(scope[v]):
            for x in yes:
                y=x^(1<<i)
                if y in no:
                    l=trace(v,x,y)
                    assert x in rect[l][0] and y in rect[l][1] and i in leaf[l]
                    a[v,l,i]+=Q(2,N)
                    edges+=1
        for l,(xx,yy) in rect.items():
            assert all(a[v,l,i]*N<=2*min(len(xx),len(yy)) for i in leaf[l])
            assert sum(a[v,l,i]**d for i in leaf[l])<=Q(4*m*m*len(xx)*len(yy),N*N)
        assert sum(a[v,l,i]**d for l in rect for i in leaf[l])<=Q(4*m*m*len(yes)*len(no),N*N)

    # For every observed T construct the marked forest, including all
    # duplicated occurrences. Strict predecessors reset at a branching node.
    def proposals(T):
        lo,hi=Counter(),Counter()
        def missing(v,head,pre,outer):
            if v in leaf:
                for i in leaf[v]:
                    assert not T>>i&1
                    size=a[head,v,i]**d
                    x,y=path_exponential(-pre/(6*r))
                    lo[i]=max(lo[i],size*x*outer[0])
                    hi[i]=max(hi[i],size*y*outer[1])
            else:
                for j in children[v]:
                    missing(j,head,pre,outer)
        def walk(v,pre):
            assert scope[v]&T
            if v in leaf:
                z=1+(scope[v]&T).bit_count()
                for i in leaf[v]:
                    if not T>>i&1:
                        l,u=rank[v,i]
                        lo[i]=max(lo[i],(1+u/(24*z))**(-2))
                        hi[i]=max(hi[i],(1+l/(24*z))**(-2))
                return
            x,y=children[v]
            if scope[x]&T and scope[y]&T:
                walk(x,Q(0))
                walk(y,Q(0))
            else:
                if scope[x]&T:
                    x,y=y,x
                missing(x,x,pre,(Q(1),Q(1)))
                walk(y,pre+p[x])
        for j,v in enumerate(roots):
            if scope[v]&T:
                walk(v,Q(0))
            elif kind!="single":
                wt=(min(Q(1),Q(r*r,len(roots))),)*2 if kind=="combination" else (
                    path_exponential(-max(Q(0),K[j]-T.bit_count()-1)))
                missing(v,v,Q(0),wt)
        assert sum(hi.values())<=beta*T.bit_count()
        return lo,hi
    scores={T:proposals(T) for T in range(1,N)}
    laws=Counter()
    route_sum=score_sum=moment_sum=pay=loss=Q(0)
    J_check=Q(0)
    for i in range(n):
        bit=1<<i
        parts={l:[0]*N for l,w in leaf.items() if i in w}
        for x in range(N):
            y=x^bit
            if answer[x]==answer[y]:
                continue
            j=next(j for j,v in enumerate(roots) if table[v][x]!=table[v][y])
            if kind=="first":
                assert sum(table[v][x]==1 for v in roots[:j])<h
            l=trace(roots[j],x,y)
            assert component[l]==j
            parts[l][x]=(answer[x&~bit]-answer[x|bit])//2
        specs={}
        probs={}
        for l,g in parts.items():
            sz=sum(x*x for x in g)
            if not sz:
                continue
            row={T:Q(x*x,N*N) for T,x in enumerate(wht(g)) if x}
            weight=Q(sz,N)
            assert sum(row.values())==weight
            specs[l]=row
            probs[l]=weight
            path=[l]
            while path[-1] in parent:
                path.append(parent[path[-1]])
            assert all(a[t,l,i]>=weight for t in path)
            assert all(a[u,l,i]>=a[v,l,i] for u,v in zip(path,path[1:]))
            # Check every local availability, and all prefixes of the
            # second-hit estimate. Include constants of either sign.
            for j,u in enumerate(path):
                assert sum(w for T,w in row.items() if T&scope[u]==0)<=a[u,l,i]*weight
                sibs=[sibling[v] for v in path[:j]]
                ss=[w for w in sibs if not scope[w]&bit]
                rare=sum((p[w] for w in sibs),Q(0))
                avoid=sum(w for T,w in row.items() if sum(bool(scope[v]&T) for v in sibs)<=1)
                if avoid:
                    assert nhi(avoid/(3*weight))<=Q(2,3)-2*rare/(3*r)
                for w in ss:
                    assert all(not g[x] or table[w][x]!=op[parent[w]] for x in range(N))
                if heavy:
                    for mask in range(1<<len(ss)):
                        chosen=[ss[j] for j in bits(mask)]
                        forbidden=sum(1<<t for t in range(n) if any(scope[c]>>t&1 for c in chosen))
                        left=sum(w for T,w in row.items() if not T&forbidden)
                        assert left**r<=weight**r*prod(1-p[v] for v in chosen)
                        laws["scopes"]+=1
            if not literal:
                rl,ru=rank[l,i]
                if rl:
                    for j in range(2,n+2):
                        v=sum(w for T,w in row.items() if 1+(scope[l]&T).bit_count()<j)
                        assert 27*rl*v*v<=32*EL*j*weight*weight
            laws["pieces"]+=1
        for T in range(1,N):
            if T&bit:
                continue
            x,y=P[T],P[T|bit]
            L,U=scores[T]
            score_sum+=U[i]*(x+y/6)
            if not y:
                continue
            J_check+=y
            assert y<=r*sum(row.get(T,0) for row in specs.values())
            assert U[i]>=L[i]>0
            pay+=y*nhi(1/L[i])
            loss+=y*nhi(x/y+Q(1,6))
            moment_sum+=y*root_bounds(1/L[i],7)[1]
            costs=[]
            for l in specs:
                v=l
                siblings=[]
                visits=0
                total=Q(0)
                while v in parent:
                    w=sibling[v]
                    if scope[w]&T:
                        visits+=1
                    if visits==2:
                        break
                    total+=p[w]
                    siblings.append(w)
                    v=parent[v]
                v=l
                while v in parent and not (scope[parent[v]]&T):
                    v=parent[v]
                price=Q(0) if scope[l]&T else nhi(1/a[v,l,i])
                if not literal:
                    price=max(price,nhi(1+rank[l,i][1]/(24*(1+(T&scope[l]).bit_count())))/2)
                cost=d*price+total/(6*r)
                if kind=="first":
                    cost+=max(Q(0),K[component[l]]-T.bit_count()-1)
                if kind=="combination":
                    cost+=nhi(max(Q(1),Q(len(roots),r*r)))
                costs.append(cost)
            best=min(costs)
            assert nlo(1/U[i])<=best
            route_sum+=y*best
            if heavy:
                erase_pair(Q(W[T],N),Q(W[T|bit],N),T.bit_count()+1)
            laws["pairs"]+=1
    assert J_check==J and score_sum<=beta*D+J/6
    lim=d*(1+nlo(C*r))+(1+nlo(3*r)+Q(2,3))/4
    if kind=="first":
        lim+=LL/32
    if kind=="combination":
        lim+=nlo(max(Q(1),Q(len(roots),r*r)))
    assert route_sum<=lim*J and pay<=lim*J
    if J:
        assert loss<=J*nlo((beta*D+J/6)/J)+lim*J
    if kind=="single":
        base=3*r*exp_bounds(Q(2,3))[0]
        moment=Q(28,11)*root_bounds(base**17,28)[0]
        assert moment_sum<=moment*J
        Kf=13+2*root_bounds((2*beta+1)*moment**7,8)[0]
        assert moment_test(answer,[HALF]*n,8)[0]<=Kf*Delta
        assert moment_test(answer,qlaw,8)[0]<=(4*(Kf+5)+1)*prod_delta
    return rectangles,edges,laws["pieces"],laws["pairs"],laws["scopes"]


def predictor_tests():
    predictor_constants()
    rnd=Random(60184)
    cases=[]
    # Exhaust all ordered two-gate signed literal formulas over two names
    # after choosing the bracketing, with contradictory pairs allowed.
    for a,b in product((1,-1),repeat=2):
        for x,y,z in product((-2,-1,1,2),repeat=3):
            cases.append(([(a,x,(b,y,z))],2,"single",1,True))
    # Repeated cancellations and an alternating long chain with distinct signs.
    t=(1,1,2)
    for i in range(3,10):
        t=(1 if i%2 else -1,i if i%3 else -i,t)
    cases.append(([t],9,"single",1,False))
    cases.append(([(-1,1,(1,-1,(-1,2,3)))],3,"single",1,True))
    cases.append(([(1,(-1,1,2),(-1,-1,3))],3,"single",1,True))
    def gate(n,m):
        labels=rnd.sample(range(n),rnd.randrange(1,n+1))
        orders=[]
        tables=[]
        for _ in range(m):
            weights={i:rnd.choice((-9,-3,-1,1,4,5,7)) for i in labels}
            cut=rnd.randrange(-3,4)
            orders.append(sorted(labels,key=lambda i:-abs(weights[i])))
            tables.append([int(sum(a*char(1<<j,x) for j,a in weights.items())>=cut)
                           for x in range(1<<n)])
        combi=[rnd.choice((-1,1)) for _ in range(1<<m)]
        if m==1:
            combi=[-1,1]
        fun=[combi[sum(y<<j for j,y in enumerate(row))] for row in zip(*tables)]
        return dict(labels=labels,orders=orders,table=fun)
    def tree(n,l,k,mode):
        row=[(rnd.choice((-1,1))*(1+rnd.randrange(n)) if not k or i%3==2 else gate(n,k))
             for i in range(l)]
        while len(row)>1:
            i=0 if mode else rnd.randrange(len(row)-1)
            row[i:i+2]=[(rnd.choice((-1,1)),*row[i:i+2])]
        return row[0]
    for j in range(50):
        n=3+j%4
        m=j%3 if j%5 else 0
        forms=[tree(n,5+j%6,m,j%4==0)]
        cases.append((forms,n,"single",1,j<25))
    for j in range(24):
        n=4+j%2
        forms=[tree(n,3+((j+i)%3),j%3,False) for i in range(3+j%2)]
        for kind in ("first","combination"):
            cases.append((forms,n,kind,1+j%2,j%4==0))
    totals=[]
    for j,(fs,n,kind,h,heavy) in enumerate(cases):
        totals.append(predictor_case(fs,n,kind,h,j,heavy))
    a,b,c,d,e=map(sum,zip(*totals))
    assert b>2000 and d>200 and e>50
    print(f"   {len(cases)} signed trees and forests, {a} rectangles, {b} routed edges, {c} pieces, {d} erased pairs, {e} avoidance checks passed")




def monotone_constants():
    d=Q(9,8)
    s=(2*d-1)/3
    assert s==Q(5,12)
    G=root_bounds((s/(1+s))**9,8)[1]
    integral=(G/s)*(1+2*d/(1+s))+8*root_bounds(1/(1+1/s),8)[1]
    assert integral<Q(17,2)
    assert 8*8*2+1+2*7*Q(17,2)==248
    assert Q(9,4)*3*5*Q(36,35)<36 and 1+Q(36,7)<Q(5,2)**2
    assert (4*root_bounds(3)[1])**16<2**16*2**8*5**9
    assert Q(2,3)*Q(3,16)==Q(1,8)
    x=Q(1,128)
    val=(3-2*x*nlo(x)/(1-x)+nhi(248/(1-x)+Q(1,6))+2*NU+2*d*nhi(5)
         +3+d+Q(3,16)*(1+nhi(3)+Q(2,3)))
    assert val<Q(53,2)*NL
    assert 2+2+2*d+Q(3,16)==Q(103,16)
    assert (2+2*d+Q(3,16))/7==Q(71,112) and 112-71==41
    assert Q(5,2)+root_bounds(3)[1]<3*path_exponential(Q(2,3))[0]
    assert Q(59,5)<Q(53,2)
    print("   monotone gates at every level: 229/8 + (103/16) log r + 2 log m + log q certified")


def ordered_overlap_check(indicators,E,masses,r):
    # Compute both closures, their individual covariances and the total
    # variance. The order here is by signs, so the top of the cube is mask 0.
    N=len(masses)
    assert sum(masses)==1
    upper={x for e in E for x in subs(e)}
    lower={x for e in E for x in range(N) if e&~x==0}
    H=[int(x in upper)-int(x in lower) for x in range(N)]
    weights=[sum(row) for row in zip(*indicators)]
    def avg(a):
        return sum(m*x for m,x in zip(masses,a))
    V=Q(0)
    h0=avg(H)
    p=sum((masses[x] for x in E),Q(0))
    for z in indicators:
        assert all(z[e]==z[b] for e in E for b in subs(e) if b in E)
        mu=avg(z)
        v=mu*(1-mu)
        assert avg([h*y for h,y in zip(H,z)])-h0*mu>=p*v
        V+=v
    assert p*p*V*V<=avg([w*w for w in weights])-avg(weights)**2<=r*V
    assert p*p*V<=r


def monotone_aux_tests():
    monotone_constants()
    n=3
    N=1<<n
    choices=[]
    for a in range(1,1<<N):
        z=[a>>x&1 for x in range(N)]
        if all(z[x]<=z[y] for x in range(N) for y in subs(x)):
            used=sum(1<<i for i in range(n) if any(z[x]!=z[x^(1<<i)] for x in range(N)))
            choices.append((z,used))
    assert len(choices)==19
    laws=[product_data(q)[0] for q in ([HALF]*3,[Q(1,2**76),Q(5,7),Q(8,9)])]
    checks=0
    for (a,A),(b,B) in combinations_with_replacement(choices,2):
        r=2 if A&B else 1
        for mask in range(1,1<<N):
            E=set(bits(mask))
            if all(a[x]==a[y] and b[x]==b[y] for x in E for y in subs(x) if y in E):
                ordered_overlap_check([a,b],E,laws[checks%2],r)
                checks+=1
    # Test (V3) on independent four-valued blocks, and combinations of a
    # common exterior, simultaneous hits, and unused variables.
    proj=0
    rnd=Random(7184)
    for k in (3,4,5):
        N=1<<(2*k+1)
        for t in range(9):
            def event(x):
                a=[(x>>(2*j))&3 for j in range(k)]
                return (sum(a)+(x>>(2*k)))%4==0 and (t<3 or a.count(2)<=t-3)
            g=[rnd.randrange(-5,6)*int(event(x)) for x in range(N)]
            if t==0:
                g=[int(event(x)) for x in range(N)]
            W=wht(g)
            mass=sum(x*x for x in W)
            inner=N//2-1
            keep=sum(a*a for T,a in enumerate(W)
                     if sum(bool((3<<(2*j))&T) for j in range(k))<=1)
            eps=Q(0)
            for e in range(2):
                valid=[x for x in range(e*(N//2),(e+1)*(N//2)) if event(x)]
                for j in range(k):
                    c=Counter((x>>(2*j))&3 for x in valid)
                    eps=max(eps,Q(max(c.values(),default=0),N//8))
            assert keep**2<=3*eps*mass**2
            assert inner==4**k-1
            proj+=1
    # At high arity use independent fair signs each copied r times.
    for n in (16,63,512,2048):
        p=Q(comb(n,n//2),1<<n)
        for r in (1,2,17):
            assert p*p*(r*n)<=4*r
            # The random-scope average is exact for each integral suffix.
            for H in (1,2,8):
                prob=Q(1,3*H)
                co=1-(1-prob)**(r*n+1)
                assert co/((r*n+1)*prob)<=1/(r*n*prob)
    print(f"   {checks} ordered-event closure and covariance tests, {proj} one-block projections, 12 duplicated orbits passed")


def monotone_case(tree,n,extra=False):
    """Trace every pivotal switch. Freeze each child in turn and recompute
    the route independently, then erase all bits of the full gate spectrum."""
    N=1<<n
    children,table,scope,V,gate,parents,leaves=[],[],[],[],{}, {},{}
    rank,raw,p,A,a={}, {},{},Counter(),Counter()
    dims=[1,1]
    paths={}
    routes=[]
    checks=Counter()
    def build(t):
        if isinstance(t,int):
            v=len(table)
            leaves[v]=t
            children.append(())
            scope.append(1<<t)
            table.append([char(1<<t,x) for x in range(N)])
            V.append(Q(1))
            return v
        seq,tests,cut=t
        cs=tuple(build(j) for j in seq)
        m=len(tests)
        v=len(table)
        children.append(cs)
        for u in cs:
            parents[u]=v
        def evaluate(z):
            results=[sum(w*x for w,x in zip(ws,z))>=tau for ws,tau,splits in tests]
            return 1 if sum(results)>=cut else -1
        gate[v]=evaluate
        scope.append(0)
        dims[0]=max(dims[0],m)
        for u in cs:
            scope[v]|=scope[u]
            raw[v,u]=[]
        for ws,tau,q0 in tests:
            dims[1]=max(dims[1],q0)
            for j in range(q0):
                pos=Q(0)
                for k in sorted(range(j,len(cs),q0),key=lambda j:-ws[j]):
                    u=cs[k]
                    raw[v,u].append((pos,tuple(cs[z] for z in range(j,len(cs),q0)
                                          if (-ws[z],z)<(-ws[k],k))))
                    assert pos==sum(V[z] for z in raw[v,u][-1][1])
                    pos+=V[u]
        for u in cs:
            row=[x for x,c in raw[v,u]]
            assert len(row)==m
            if min(row)==0:
                rank[u]=(Q(0),Q(0))
            else:
                h=[root_bounds(1/x) for x in row]
                rank[u]=tuple(sum(a0[j] for a0 in h)**(-2) for j in (1,0))
        values=[evaluate([table[j][x] for j in cs]) for x in range(N)]
        table.append(values)
        V.append(1-Q(sum(values),N)**2)
        return v
    root=build(tree)
    r=max(Counter(leaves.values()).values())
    m,q=dims
    beta=248*r*r*q*m*m
    for l in leaves:
        z=l
        path=[]
        while z in parents:
            path.append((parents[z],z))
            z=parents[z]
        paths[l]=path
    def switch(t,i,x,freeze=None):
        low=x|(1<<i)
        high=x&~(1<<i)
        cs=children[t]
        z=[table[v][low] for v in cs]
        if freeze is not None:
            y,b=freeze
            z[cs.index(y)]=b
        last=gate[t](z)
        step=None
        for k,v in enumerate(cs):
            if freeze is not None and freeze[0]==v:
                continue
            z[k]=table[v][high]
            ans=gate[t](z)
            assert ans>=last
            if last!=ans:
                assert step is None
                step=(v,routes[v][i][high])
                assert step[1] is not None
            last=ans
        return step
    for t,cs in enumerate(children):
        local={i:[None]*N for i in range(n)}
        for i in bits(scope[t]):
            for x in range(N):
                if x>>i&1:
                    continue
                z=x|(1<<i)
                pivot=(table[t][x]-table[t][z])//2
                assert pivot in (0,1)
                if cs:
                    changed=switch(t,i,x)
                    assert bool(changed)==bool(pivot)
                    if not pivot:
                        continue
                    v,l=changed
                else:
                    l=t
                assert leaves[l]==i
                local[i][x]=local[i][z]=l
                a[t,l]+=Q(2,N)
                checks['routes']+=1
            assert sum(a[t,l] for l,j in leaves.items() if j==i)==Q(wht(table[t])[1<<i],N)
        routes.append(local)
        assert sum(a[t,l]**2 for l in leaves)<=V[t]
        for y in cs:
            fail=0
            cnt=Counter()
            for sign in (-1,1):
                opt=[]
                for x in range(N):
                    val=gate[t]([sign if w==y else table[w][x] for w in cs])
                    opt.append(val)
                    fail+=int(val!=sign)
                for i in bits(scope[t]):
                    for x in range(N):
                        if x>>i&1:
                            continue
                        label=switch(t,i,x,(y,sign))
                        assert bool(label)==(opt[x]!=opt[x|(1<<i)])
                        if label:
                            A[t,y,label[1]]+=Q(2,N)
                            cnt[x,i,label[1]]+=1
            for i in bits(scope[t]):
                for x,l in enumerate(routes[t][i]):
                    if l is not None and (t,y) not in paths[l]:
                        assert cnt[x&~(1<<i),i,l]>0
                        checks['freeze']+=1
            p[t,y]=Q(fail,N)
            assert p[t,y]<=1
            assert sum(A[t,y,l]**2 for l in leaves)<=8*p[t,y]*(1-p[t,y]/2)
        for h in range(1,len(cs)+1):
            area=sum(V[w]*root_bounds((1+rank[w][0]/(7*r*h))**(-9),8)[1] for w in cs)
            assert area<=q*(m+Q(17,2)*m*m*7*r*h)
    f=table[root]
    P=[Q(x*x,N*N) for x in wht(f)]
    D=sum(S.bit_count()*w for S,w in enumerate(P))
    Delta=D-1+P[0]
    J=D-sum(P[1<<i] for i in range(n))
    cap=Q(53,2)+Q(103,16)*loglo(r)+2*loglo(m)+loglo(q)
    assert bounds((w,1/w) for w in P[1:] if w)[1]<=cap*Delta
    law=[(Q(1,2**83),Q(2,7),1-Q(1,2**46),HALF,Q(6,7))[i%5] for i in range(n)]
    data=profile(f,law)
    assert data[5][1]<=(cap+Q(17,8))*(sum(data[4])-1+data[3][0])
    records={}
    low=[Counter() for T in range(N)]
    high=[Counter() for T in range(N)]
    for T in range(N):
        if T and not T&scope[root]:
            continue
        def walk(v,pre,old):
            if v in leaves:
                if not T&scope[v]:
                    records[T,v]=old
                return
            cs=children[v]
            touched=[u for u in cs if scope[u]&T]
            h=len(touched)
            if not h:
                for u in cs:
                    walk(u,pre,old)
            elif h==1:
                y=touched[0]
                for u in cs:
                    if u==y:
                        walk(u,pre+p[v,y],None)
                    else:
                        walk(u,Q(0),(v,u,h,y,pre))
            else:
                for u in cs:
                    walk(u,Q(0),None if u in touched else (v,u,h,None,Q(0)))
        walk(root,Q(0),None)
        if not T:
            continue
        for l,i in leaves.items():
            if T>>i&1:
                continue
            t,v,h,y,pre=records[T,l]
            if h==1:
                coeff=min(Q(1),A[t,y,l])**2
                lower,upper=path_exponential(-pre/(8*r))
            else:
                coeff=a[v,l]**2
                lower=root_bounds((1+rank[v][1]/(7*r*h))**(-9),8)[0]
                upper=root_bounds((1+rank[v][0]/(7*r*h))**(-9),8)[1]
            low[T][i]=max(low[T][i],coeff*lower)
            high[T][i]=max(high[T][i],coeff*upper)
        assert sum(high[T].values())<=beta*T.bit_count()

    for l,i in leaves.items():
        w=a[root,l]
        if not w:
            continue
        path=paths[l]
        g=[int(j==l) for j in routes[root][i]]
        row={T:Q(x*x,N*N) for T,x in enumerate(wht(g)) if x}
        assert sum(row.values())==w
        assert all(not(T>>i&1) for T in row)
        for t,v in path:
            assert a[t,l]<=a[v,l]
            assert sum(b for T,b in row.items() if not T&scope[t])<=w*a[t,l]
            cs=children[t]
            for H in range(1,len(cs)+1):
                u=sum(b for T,b in row.items()
                      if sum(bool(scope[z]&T) for z in cs if z!=v)<=H)
                assert u*u*rank[v][0]<=36*r*H*w*w
            priv={y:scope[y]&~(1<<i) for y in cs if y!=v}
            for y in priv:
                for z in cs:
                    if y!=z:
                        priv[y]&=~scope[z]
                for x in subs(priv[y]):
                    mass=sum(int(l==routes[t][i][u]) for u in range(N) if u&priv[y]==x)
                    assert Q(mass,1<<(n-priv[y].bit_count()))<=A[t,y,l]
                    checks['fibers']+=1
            if extra:
                eligible=[u for u in cs if u!=v and not (scope[u]>>i&1)]
                for mask in range(1<<len(eligible)):
                    select=[eligible[j] for j in bits(mask)]
                    # The full set of chosen predecessors is enough for the
                    # zero-coordinate check. Cover every choice and its exterior.
                    U=0
                    for y in select:
                        U|=scope[y]
                    cost=Q(0)
                    for _,pred in raw[t,v]:
                        val=sum((V[y] for y in select if y in pred),Q(0))
                        cost+=min(Q(1),2*root_bounds(r/val)[1]) if val else 1
                    keep=sum(b for T,b in row.items() if T&U==0)
                    assert keep<=w*cost
                    for x in subs((N-1)^U):
                        active=[x|y for y in subs(U) if g[x|y]]
                        assert len(active)<=cost*(1<<U.bit_count())
                        if len(raw[t,v])==1:
                            preds=[j for j in select if j in raw[t,v][0][1]]
                            for z in active:
                                for k in active:
                                    if not k&~z:
                                        assert all(table[j][k]==table[j][z] for j in preds)
                        checks['condition']+=1
        tailA,tailB,tailX=Counter(),Counter(),Counter()
        for T,mass in row.items():
            first=None
            hit=0
            acc=Q(0)
            for t,v in path:
                hit_here=sum(bool(scope[j]&T) for j in children[t] if j!=v)
                if hit_here:
                    hit+=1
                    if hit==2:
                        break
                    first=(t,v,hit_here)
                acc+=p[t,v]
            if T:
                assert first is not None
                t,v,h,y,pre=records[T,l]
                assert first==(t,v,h) and pre<=acc
                assert low[T][i]>0
                tailA[a[v,l]]+=mass
                if h==1:
                    tailB[min(Q(1),A[t,y,l])]+=mass
                    assert a[t,l]<=A[t,y,l]
                else:
                    tailX[1+rank[v][0]/(7*r*h)]+=mass
            else:
                tailA[a[root,l]]+=mass
                tailX[max((1+rank[v][0]/(7*r) for t,v in path),default=Q(1))]+=mass
        for z in tailA:
            assert sum(b for x,b in tailA.items() if x<=z)<=w*z
        for z in tailB:
            assert sum(b for x,b in tailB.items() if x<=z)**2<=3*w*w*z
        for z in tailX:
            assert 4*sum(b for x,b in tailX.items() if x>=z)**2*z<=25*w*w
        for h in range(1,len(path)+1):
            pref=path[:h]
            sides=[tuple(j for j in children[t] if j!=u) for t,u in pref]
            mass=sum(b for T,b in row.items()
                     if sum(any(scope[j]&T for j in layer) for layer in sides)<=1)
            assert sum(any(scope[j]>>i&1 for j in layer) for layer in sides)<=r-1
            if mass:
                assert nhi(mass/(3*w))<=Q(2,3)-2*sum(p[t,u] for t,u in pref)/(3*r)
            checks['prefix']+=1
        checks['pieces']+=1
    loss=moment=Q(0)
    for S,w in enumerate(P):
        if not w or S.bit_count()<2:
            continue
        for i in bits(S):
            y=low[S^(1<<i)][i]
            assert y>0
            loss+=w*nhi(1/y)
            moment+=w*root_bounds(1/y,7)[1]
            checks['erase']+=1
    z=Q(3,16)
    d=Q(9,8)
    assert loss<=J*(2*nlo(2*r)+2*d*nlo(5*r)+3+d+z*(1+nlo(3*r)+Q(2,3)))
    ref=3*r*path_exponential(Q(2,3))[0]
    c=Q(112,41)*root_bounds(ref**71,112)[0]
    assert moment<=c*J
    if extra:
        K=13+2*root_bounds((2*beta+1)*c**7,8)[0]
        assert moment_test(f,[HALF]*n,8)[0]<=K*Delta
        assert moment_test(f,law,8)[0]<=(4*(K+5)+1)*(sum(data[4])-1+data[3][0])
    return checks


def monotone_tests():
    monotone_aux_tests()
    rnd=Random(7184184)
    def mix(seq,j):
        k=len(seq)
        if j==0:
            return (seq,[([1]*k,0,1)],1)
        m=rnd.randint(1,3)
        tests=[]
        for _ in range(m):
            weights=[rnd.choice([0,1,1,2,3,7,9]) for _ in seq]
            tau=rnd.randint(-max(1,sum(weights)//2),max(1,sum(weights)//2))
            tests.append((weights,tau,1+(j%4==0)))
        return (seq,tests,rnd.randint(1,m))
    def flat(seq,cut):
        return (seq,[([1]*len(seq),cut,1)],1)
    cases=[]
    for a,b,c in product(range(3),repeat=3):
        for k in (-1,1,3):
            cases.append((flat([flat([a,b,c],k),b,c],1),3,True))
    for j in range(42):
        n=4+j%4
        seq=list(range(n))+[rnd.randrange(n) for _ in range(2+j%7)]
        rnd.shuffle(seq)
        while len(seq)>1:
            s=rnd.randint(2,min(6,len(seq)))
            k=rnd.randrange(len(seq)-s+1)
            seq[k:k+s]=[mix(seq[k:k+s],0 if j%3==0 else j)]
        cases.append((seq[0],n,j<12))
    chain=0
    for j in range(1,9):
        chain=flat([chain,j,(j+2)%8],1)
    cases.append((chain,9,False))
    cases.append((flat(list(range(10)),1),10,False))
    cases.append((flat([flat([i,(i+1)%7],2) for i in range(7)],-1),7,True))
    cases.append((flat([flat([i,(i+1)%7],0) for i in range(7)],1),7,True))
    totals=Counter()
    for tree,n,extra in cases:
        totals.update(monotone_case(tree,n,extra))
    assert min(totals[k] for k in ('freeze','condition','routes','fibers','prefix','pieces','erase'))>50
    print(f"   {len(cases)} increasing trees, {totals['routes']} pivotal routes, {totals['freeze']} frozen switches, {totals['fibers']} exclusive fibers, {totals['condition']} conditional checks, {totals['erase']} erased pairs passed")




def codeword_tests():
    checked=0
    for n,r in ((3,2),(4,2),(3,3)):
        words=[]
        for x in range(1<<n):
            digits=[(1 if x>>i&1 else (1<<r)-2) for i in range(n)]
            words.append(sum(z<<(i*r) for i,z in enumerate(digits)))
        def prefix(x):
            return [(x&((1<<j)-1)).bit_count() for j in range(1,r*n+1)]
        rows=list(map(prefix,words))
        allowed=[]
        for x in range(1<<(r*n)):
            p=prefix(x)
            allowed.append(sum(1<<i for i,z in enumerate(rows) if all(u>=v for u,v in zip(p,z))))
        for x,w in enumerate(words):
            assert allowed[w]==(sum(1<<y for y in subs(x)) if r==2 else 1<<x)
        for x,m in enumerate(allowed):
            for j in range(r*n):
                if not x>>j&1:
                    assert m&~allowed[x|(1<<j)]==0
                else:
                    for k in range(j):
                        if not x>>k&1:
                            assert m&~allowed[x^(1<<j)^(1<<k)]==0
        count=0
        for truth in range(1<<(1<<n)):
            if r==2 and any(truth&allowed[w] and not truth>>i&1 for i,w in enumerate(words)):
                continue
            assert all(bool(truth&allowed[w])==bool(truth>>i&1) for i,w in enumerate(words))
            count+=1
        assert count=={(3,2):20,(4,2):168,(3,3):256}[n,r]
        checked+=count
    print(f"   {checked} regular-gate embeddings, all bit increases and all favorable swaps passed")


def xor_case(n,kind,trial,rnd):
    # Independent mixed-sign components. The witness chooses a possibly
    # different retained intersection for the local route and the XOR.
    N=1<<n
    table,scope,cs,signs=[],[],[],[]
    root,leaf,parent,component,ops=[],{}, {},{},{}
    rank={}
    m=1
    def add(c,scope0,f,children,flips):
        t=len(table)
        scope.append(scope0)
        table.append(f)
        cs.append(tuple(children))
        signs.append(flips)
        component[t]=c
        for v in children:
            parent[v]=t
        if not children:
            leaf[t]=scope0
        return t
    for c in range(3+trial%2):
        names=[j for j in range(n) if j==0 or (j-1-c)%n!=0]
        if trial%4==0:
            names=[j for j in range(n) if j in (0,1+(c%(n-1)))]
        if trial%4==2:
            names.append(c%n)
        if trial==8:
            names=list(range(0,n-1)) if c!=2 else [n-1]
        flips=rnd.randrange(N) if trial!=8 else (0 if c<2 else 1<<(n-1))
        nodes=[]
        rnd.shuffle(names)
        for j in names:
            if kind==2:
                other=rnd.choice(names)
                mask=(1<<j)|(1<<other)
                ws=[]
                for _ in range(1+(c+trial)%2):
                    ws.append({i:rnd.choice((1,2,-3)) for i in bits(mask)})
                m=max(m,len(ws))
                f=[prod(1 if sum(a*char(1<<i,x) for i,a in weights.items())>=1 else -1
                        for weights in ws) for x in range(N)]
                v=add(c,mask,f,[],flips)
                ids=list(bits(mask))
                orders=[[ids.index(k) for k in sorted(w,key=lambda k:-abs(w[k]))] for w in ws]
                _,rr=rank_intervals([HALF]*len(ids),orders)
                for i,z in zip(ids,rr):
                    rank[v,i]=z
            else:
                bit=1<<j
                ff=flips if kind==3 or trial==8 else rnd.randrange(N)
                v=add(c,bit,[char(bit,x^ff) for x in range(N)],[],ff)
            nodes.append(v)
        while len(nodes)>1:
            k=min(len(nodes),2 if kind!=3 else 3+trial%2)
            us=nodes[:k]
            weights=[i%2+1 if kind==3 else 1 for i in range(k)]
            cut=rnd.choice((0,1)) if trial!=8 else sum(weights)
            f=[1 if sum(a*table[u][x] for a,u in zip(weights,us))>=cut else -1
               for x in range(N)]
            rr=0
            for u in us:
                rr|=scope[u]
            v=add(c,rr,f,us,flips)
            ops[v]=(weights,cut)
            nodes[:k]=[v]
        root.append(nodes[0])
    names=[scope[z] for z in root]
    r=max(sum(bool(k>>i&1) for k in leaf.values()) for i in range(n))
    cap=0
    pattern={}
    for i in range(n):
        incident=[c for c,S in enumerate(names) if S>>i&1]
        for c in incident:
            unique={names[c]}
            for j in incident:
                unique|={S&names[j] for S in unique}
            pattern[i,c]=sorted(unique)
            cap=max(cap,len(unique))
    assert 1<=cap<=2**(r-1)
    f=[prod(table[v][x] for v in root) for x in range(N)]
    _,_,_,P,I,H=profile(f,[HALF]*n)
    delta=sum(I)-1+P[0]
    J=sum(I)-sum(P[1<<i] for i in range(n))
    if kind==3:
        D,C,alpha,B=2,Q(1),Q(71,16),248
        constant=Q(53,2)+Q(103,16)*loglo(r)
    else:
        D,C,alpha,B=(2,Q(1),Q(9,4),48) if kind==1 else (4,Q(3,2),Q(17,4),109)
        constant=Q(14 if kind==1 else Q(41,2))+(2+alpha)*loglo(r)+2*loglo(m)
    constant+=HALF+alpha*loglo(cap)
    assert H[1]<=constant*delta
    law=[(Q(1,2**45),HALF,1-Q(1,2**82),Q(3,8))[i%4] for i in range(n)]
    data=profile(f,law)
    assert data[5][1]<=(constant+Q(17,8))*(sum(data[4])-1+data[3][0])
    a=Counter()
    def trace(v,i,x):
        j=1<<i
        assert table[v][x]!=table[v][x^j]
        while cs[v]:
            if kind!=3:
                v=next(u for u in cs[v] if table[u][x]!=table[u][x^j])
            else:
                low=(x&~j)|((signs[v]^j)&j)
                high=low^j
                weights,tau=ops[v]
                acc=sum(w*table[u][low] for u,w in zip(cs[v],weights))
                assert acc<tau
                for u,w in zip(cs[v],weights):
                    acc+=w*(table[u][high]-table[u][low])
                    if acc>=tau:
                        v=u
                        break
                else:
                    raise AssertionError("no monotone switch")
        return v
    for t,g in enumerate(table):
        for i in bits(scope[t]):
            for x in range(N):
                if g[x]!=g[x^(1<<i)]:
                    a[t,trace(t,i,x),i]+=Q(1,N)
    counts=Counter()
    budget=Q(0)
    for i,rho in enumerate(I):
        if not rho:
            continue
        ii=1<<i
        flip=lambda j,x:table[root[j]][x]!=table[root[j]][x^ii]
        pivotal=lambda x:f[x]!=f[x^ii]
        occ=[l for l,k in leaf.items() if k&ii]
        out={l:[0]*N for l in occ}
        norm=Counter()
        full={l:[0]*(N*N) for l in occ} if n<=4 else {}
        for x in range(N):
            if not pivotal(x):
                continue
            for y in range(N):
                assignments=[]
                for j,u in enumerate(root):
                    if not scope[u]&ii:
                        continue
                    hybrid=[(x&v)|(y&~v) for v in pattern[i,j]]
                    global_z=[z for z in hybrid if pivotal(z)]
                    local_z=[z for z in hybrid if flip(j,z)]
                    if global_z and local_z:
                        # Prefer a witness in a component that does not
                        # change at the original point.
                        z=local_z[0]
                        assignments.append((int(flip(j,x)),j,z,global_z[0]))
                real,j,z,z2=min(assignments)
                assert pivotal(z2) and flip(j,z)
                l=trace(root[j],i,z)
                counts['hybrid']+=1
                counts['masked']+=not real
                counts['different']+=z2!=z
                val=(f[x&~ii]-f[x|ii])//2
                out[l][x]+=val
                norm[l]+=1
                if full:
                    full[l][x+N*y]=val
        assert sum(norm.values())==rho*N*N
        assert all(sum(arr[x] for arr in out.values())==N*(f[x&~ii]-f[x|ii])//2 for x in range(N))
        rows={}
        for l in occ:
            if not norm[l]:
                continue
            mass=Q(norm[l],N*N)
            ww=wht(out[l])
            if full:
                assert wht(full[l])[:N]==ww
            weights=[Q(w*w,N**4) for w in ww]
            rows[l]=weights
            c=component[l]
            assert sum(weights)<=mass and a[root[c],l,i]>0
            assert sum(w for T,w in enumerate(weights) if not T&names[c])<=cap*rho*mass
            v=l
            while True:
                keep=sum(w for T,w in enumerate(weights) if not T&scope[v])
                assert keep<=cap*a[v,l,i]*mass
                counts['projections']+=1
                if v not in parent:
                    break
                v=parent[v]
            if kind==2:
                lo,hi=rank[l,i]
                if lo:
                    for k in range(2,n+2):
                        v=sum(w for T,w in enumerate(weights) if 1+(T&scope[l]).bit_count()<k)
                        assert v*v*lo*27<=cap*cap*32*EL*k*mass*mass
        price=nhi(max(Q(1),1/(4*rho)))
        miss=Q(0)
        for T in range(N):
            if T&ii or not P[T|ii]:
                continue
            w=P[T|ii]
            total=sum(row[T] for row in rows.values())
            assert w<=r*total
            for l,row in rows.items():
                if not T&names[component[l]]:
                    miss+=w*row[T]/total
        assert miss<=cap*r*rho*rho
        x=(2*nlo(2*r*cap)+Q(9,4)*nlo(5*r*cap)) if kind==3 else D*nlo(C*r*cap)
        budget+=max(Q(0),price-x)*miss
        counts['pieces']+=len(rows)
    assert budget<=sum(I)/4
    if n<=5:
        term=3*r*cap*path_exponential(Q(2,3))[0]
        num,den=(71,112) if kind==3 else (17,28)
        level=Q(den,den-num)*root_bounds(term**num,den)[0]
        base=B*r*r*m*m+4
        K=13+2*root_bounds((2*base+1)*level**7,8)[0]
        assert moment_test(f,[HALF]*n,8)[0]<=K*delta
    return counts

def xor_formula_tests():
    assert nhi(1+Q(4,48))+Q(1,4)<NL/2
    assert 1+root_bounds(3)[1]+Q(1,4)<3*exp_bounds(Q(2,3))[0]
    assert Q(129,8)==14+Q(17,8) and Q(181,8)==Q(41,2)+Q(17,8)
    assert Q(229,8)==Q(53,2)+Q(17,8)
    rnd=Random(718411)
    counts=Counter()
    for kind in (1,2,3):
        for trial in range(12):
            counts.update(xor_case(4+trial%3,kind,trial,rnd))
    assert counts['different']>0 and counts['masked']>0
    print(f"   36 XOR forests, {counts['hybrid']} hybrid witnesses, {counts['masked']} originally masked switches, {counts['different']} distinct settings, {counts['projections']} projected routes passed")



def central_slope(d):
    """The binomial density peak, affine upper-envelope slope, and knot."""
    den=1<<d
    peak=comb(d,d//2)
    num=0
    div=1
    prev=0
    c=1
    for j in range(d+1):
        # Descending layer, c=binom(d,j), prev=sum of preceding layer sizes.
        if prev and c*(c-1)*div>num*prev:
            num,div=c*(c-1),prev
        prev+=c
        c=c*(d-j)//(j+1)
    assert prev==den and div>0
    return Q(peak,den),Q(num,div*den)


def gap_ref(d):
    if d<3:
        return (HALF,Q(1,6),Q(1,12))[d]
    j=(d+1)//2
    return Q(comb(2*j,j),4**j*6*(j+1))


def fair_gap_certificate():
    """Fair gates. Exact piecewise-affine envelopes and a telescoping tail."""
    n=1024
    def top(x):
        return -((-x)//1)
    beta=top(log_bounds(3)[1])
    target=(3*UNIT+log_bounds(3)[0])*UNIT
    assert 1<LL and beta<3*LL*UNIT
    assert loghi(24+2*EU)<Q(122,25)
    assert sum(gap_ref(d) for d in range(3))==Q(3,4)
    assert gap_ref(2)/gap_ref(3)==4
    knots={Q(0)}
    data=[]
    for d in [1,2]+list(range(3,n,2)):
        M,c=central_slope(d)
        if c:
            knots.add((M-Q(1,1<<d))/c)
        if d>=5:
            assert gap_ref(d-1)/gap_ref(d)==1+Q(3,d)
            assert M*Q(1,d)==Q(comb(d-1,(d-1)//2),2**(d-1))-M
        ratio=gap_ref(d-1)/gap_ref(d)
        assert ratio>=1
        data.append((d,top(log_bounds(ratio)[1]),top(M*UNIT),
                     top(c*UNIT),top(Q(UNIT,1<<d))))
    tail=top(3*LU*M*UNIT)
    slack=target
    for a in sorted(knots):
        phi=Q(2) if not a else bounds([(2*(a+1),(a+1)/(a+HALF)),
                                        (2*a,a/(a+HALF))])[1]
        z=(UNIT+top(phi*UNIT))*UNIT
        for d,jump,cap,slope,start in data:
            u=min(cap,start+(slope*a.numerator+a.denominator-1)//a.denominator)
            z+=jump*u
            if d!=1:
                slack=min(slack,target-z-beta*u)
        slack=min(slack,target-z-tail*UNIT)
    assert slack>0
    print(f"   {len(knots)} exact gap knots through length {n}, infinite tail and fair constant log2(24+2e) < 4.88 certified")




def fair_gap_test():
    """Compare spectral gaps to direct conditional pivot counts and entropy."""
    rnd=Random(84711)
    tests=[]
    # Exhaust only after orienting and sorting. Generate all upsets in n<=4.
    for n in range(1,5):
        N=1<<n
        links=[]
        for x in range(N):
            for i in bits(x):
                links.append((x,x^(1<<i)))
                for j in range(i+1,n):
                    if not x>>j&1:
                        links.append((x,x^(1<<i)^(1<<j)))
        for mask in range(1<<N):
            if all(not (mask>>x&1) or mask>>y&1 for x,y in links):
                tests.append([2*(mask>>x&1)-1 for x in range(N)])
    tests.append([1 if not x&3 or x.bit_count()<=2 else -1 for x in range(64)])
    for h in range(44):
        n=3+h%7
        a=sorted([rnd.randrange(14) for j in range(n)],reverse=True)
        b=rnd.randrange(-sum(a),sum(a)+1)
        tests.append([1 if sum(t*char(1<<j,x) for j,t in enumerate(a))>=b else -1
                      for x in range(1<<n)])
    suffixes=tails=cuts=0
    for f in tests:
        N=len(f)
        n=N.bit_length()-1
        if sum(f)>0:
            f=[-t for t in reversed(f)]
        W,I,H=uniform(f)
        if not I:
            continue
        p=Q(f.count(1),N)
        V=4*p*(1-p)
        assert 0<p<=HALF and H[1]<=loglo(24+2*EL)*I
        P=[Q(t*t,N*N) for t in W]
        cuts+=fair_plus_test(f,P,I,V)
        activation=[(-4*p,1/p)]
        gap_cost=[]
        for S in range(1,N):
            last=-1
            if P[S]:
                for j in bits(S):
                    gap_cost.append((P[S],1/gap_ref(j-last-1)))
                    last=j
        length=V/I
        cash=[(V,1/V)]
        if V<1:
            cash.append((1-V,1/(1-V)))
        cash.append((V,1/length))
        if length<1:
            cash.append((I-V,1/(1-length)))
        check_log_nonnegative(cash+gap_cost+[(-p,1/p) for p in P if p])
        sum_c=sum_v=Q(0)
        for i in range(n):
            bit=1<<i
            suffix=range(0,N,bit*2)
            wt=Q(1,len(suffix))
            gaps=[Q(0)]*(i+1)
            for x in suffix:
                C={j for j in range(bit) if f[x|j]!=f[x|bit|j]}
                B={j for j in range(bit) if f[x|bit|j]==1}
                if not C:
                    continue
                suffixes+=1
                assert not C&B
                assert all(not ((z&j)==z and z!=j) or z in B for j in C for z in range(bit))
                c=Q(len(C),bit)
                b=Q(len(B),bit)
                z=b/c
                increments=[(2*(z+1),(z+1)/(z+HALF))]
                if z:
                    increments.append((2*z,z/(z+HALF)))
                activation.extend((c*wt*t,y) for t,y in increments)
                sum_c+=wt*c
                sum_v+=wt*c*c
                charge=[(1,2),(c,3)]
                for d in range(i+1):
                    R=(1<<(i-d))-1
                    fib=Counter(j&R for j in C)
                    e=Q(sum(a*a for a in fib.values()),(1<<d)*len(C))
                    gaps[d]+=wt*c*e
                    if d:
                        M,Ld=central_slope(d)
                        assert e<=min(M,Q(1,1<<d)+Ld*z)
                        charge.append((e,gap_ref(d-1)/gap_ref(d)))
                    tails+=1
                check_log_nonnegative([(1,24)]+[(-a,b) for a,b in charge+increments])
            for d,t in enumerate(gaps):
                mask=bit-(bit>>d)
                assert t==sum(a for S,a in enumerate(P) if S&bit and not S&mask)
                if d:
                    gap_cost.append((-t,gap_ref(d-1)/gap_ref(d)))
            gap_cost.append((-gaps[0],2))
        assert sum_c==I and sum_v==V and log_identity(activation) and log_identity(gap_cost)
    print(f"   {len(tests)} ordered fair gates, {suffixes} nontrivial suffixes, {tails} conditional gap identities, {cuts} corrected pivot tests passed")




def posterior(f,s=Q(1)):
    """M_s via two independent upper zeta transforms with integer weights."""
    W=wht(f)
    N=len(f)
    n=N.bit_length()-1
    assert 0<s<=1
    w=[x*x for x in W]
    one=[s.numerator**j*s.denominator**(n-j) for j in range(n+1)]
    m=[x*one[i.bit_count()] for i,x in enumerate(w)]
    g=superset_sum(m)
    add=superset_sum([i.bit_count()*x for i,x in enumerate(m)])
    D=Q(sum(i.bit_count()*x for i,x in enumerate(w)),N*N)
    group=Counter()
    for i,x in enumerate(w):
        if x:
            assert g[i]>0 and add[i]>=i.bit_count()*g[i]
            group[add[i]-i.bit_count()*g[i],g[i],bool(i)]+=x
    M=sum((Q(w0*x,d*N*N) for (x,d,_),w0 in group.items()),Q(0))
    Mplus=sum((Q(w0*x,d*N*N) for (x,d,o),w0 in group.items() if o),Q(0))
    if s==1:
        assert M-Mplus==D*Q(W[0]**2,N*N)
    return Q(f.count(1),N),D,Mplus,M


def posterior_combine(a,b,use_and):
    p,u,r=a[:3]
    q,v,t=b[:3]
    if not use_and:
        p,q=1-p,1-q
    bias=p*q if use_and else 1-p*q
    D=q*u+p*v
    m=q*r+p*t+p*q*((1-q)*u+(1-p)*v)
    return bias,D,m,m+D*(1-2*bias)**2


def posterior_tests():
    r=Random(1233041)
    count=0
    for _ in range(32):
        x=[r.choice((-1,1)) for _ in range(8)]
        y=[r.choice((-1,1)) for _ in range(16)]
        for op in (min,max):
            f=[op(a,b) for a in x for b in y]
            assert posterior(f)==posterior_combine(posterior(x),posterior(y),op is min)
            count+=1
    f=[1,-1]
    a=posterior(f)
    for h in range(1,13):
        b=posterior_combine(a,a,a[0]>=HALF)
        p=max(a[0],1-a[0])
        assert Q(1,4)<=b[0]<=Q(3,4)
        assert b[2]/b[1]==a[2]/a[1]+p*(1-p)
        assert Q(3,16)*h<=b[2]/b[1]<=nlo(2)*h
        if h<=4:
            op=min if a[0]>=HALF else max
            f=[op(x,y) for x in f for y in f]
            assert posterior(f)==b
        a=b
    # Small truth tables for the threshold chain. Check the threshold
    # implementation by integer scores at every input and the endpoint
    # formula independently by integer Walsh transformation.
    for j in range(4):
        n=2*j+1
        score=[n-x.bit_count() for x in range(1<<n)]
        cut=j+1
        f=[1 if a>=cut else -1 for a in score]
        a=posterior(f)
        initial=a[1]
        assert initial==n*Q(comb(2*j,j),4**j)
        for d in range(1,6):
            use=a[0]>=HALF
            weight=max(score)+1
            if use:
                cut+=weight
            score=[y+w for w in (weight,0) for y in score]
            f=[(min if use else max)(x,y) for y in (1,-1) for x in f]
            assert f==[1 if v>=cut else -1 for v in score]
            a=posterior_combine(a,posterior([1,-1]),use)
            assert a==posterior(f) and a[2]>=Q(d,2**(d+2))*initial
            count+=1
    for d in range(1,5):
        j=2**(2*d+2)
        D=(2*j+1)*Q(comb(2*j,j),4**j)
        assert D>2**(d+1)
        assert d*D/2**(d+2)>Q(d,8)*(D/2**d+2)
    assert Q(3,16)==Q(1,4)*Q(3,4)
    assert (4*HALF*(1-HALF**2))**2>=2
    assert Q(1,2)<root_bounds(HALF)[0]<root_bounds(HALF)[1]<Q(3,4)
    assert Q(3,2)**14>2**8 and (Q(1,2))**2==Q(1,4)
    # The repeated formula with actual shared inputs and every data mask.
    B=[1 if not x&3 or not x&4 else -1 for x in range(8)]
    b,I=posterior(B)[:2]
    for m in range(1,5):
        n=2*m
        zbit=1<<n
        masks=[3<<(2*j) for j in range(m)]
        f=[]
        for x in range(8<<(n+1)):
            f.append(1 if (not x&zbit and all(x&s!=s for s in masks))
                     or (not x&(zbit-1) and B[x>>(n+1)]==1) else -1)
        w=wht(f)
        weights=[s*s for s in w]
        g=superset_sum(weights)
        extra=superset_sum([v*(i>>(n+1)).bit_count() for i,v in enumerate(weights)])
        t=Q(1,4**m)
        good=actual=Q(0)
        for S in range(1,zbit):
            k=S.bit_count()
            l=sum(bool(S&s) for s in masks)
            c=3**(m-l)
            assert Q(w[S],len(f))==t*((-1)**(k-l)*c+b)
            assert Q(g[S],len(f)**2)==2*t*(c+b)/2**k
            assert Q(extra[S],len(f)**2)==t*I/2**(k+1)
            if (k-l)%2==0:
                good+=c
                actual+=Q(weights[S]*extra[S],len(f)**2*g[S])
        assert good==Q(6**m+4**m,2)-3**m and actual>=t*t*I*good/4
        if m>=2:
            assert good>=Q(6**m,4)
        assert posterior(f)[3]>=actual
    # m*(3/4)^(m-1) peaks at m=3,4. The other term decreases from 1.
    assert 3*Q(3,4)**2==4*Q(3,4)**3<2 and 4*Q(1,4)==1
    assert 1+Q(2+1,2)+Q(8,2)<=8
    for m in range(2,65):
        assert Q(6**m+4**m,2)-3**m>=Q(6**m,4)
        assert (8*m+12)//4==2*m+3
        assert Q(6**m,4*4*4**m)==Q(3,2)**m/16
    print(f"   spectral supersets: {count} binary joins, complete trees through 16 inputs, 4 majority orbits and 4 shared-input families passed")
    tilted_posterior_tests()


def tilted_posterior_tests():
    for w in (1,2):
        b=1<<w
        n=b*w
        f=[]
        for x in range(1<<(n+w)):
            g=any(not x&((b-1)<<(j*w)) for j in range(b))
            f.append(char((1<<n)-1,x) if not x>>n else 1 if g else -1)
        vals=wht(f)
        weights=[a*a for a in vals]
        grouped=[sum(weights[x|(y<<n)] for y in range(b)) for x in range(1<<n)]
        a=Q(b-1,b)**(b-1)
        v=superset_sum(grouped)
        for S in range(1,b):
            assert Q(weights[S],len(f)**2)==Q(b-1,b)**2*4*a*a/(b*b)
            assert Q(v[S],len(f)**2)==Q(1,b)+Q(b-1,b)*4*a/(b*2**S.bit_count())
        assert Q(grouped[-1],len(f)**2)>=Q(1,b)
        post=[posterior(f,s)[3] for s in (HALF,Q(3,4),1-Q(1,16*b),Q(1))]
        assert post==sorted(post)
    assert NL>HALF and Q(2,8)==Q(1,4)
    assert 2*2*Q(1,4)**2==Q(1,4)
    assert Q(1,8)*HALF*HALF/4==Q(1,128)
    assert Q(1,128*16)==Q(1,2048)
    for w in range(8,13):
        b=1<<w
        n=b*w
        t=Q(1,b)
        s=1-Q(1,16*b)
        assert Q(n+w,16*b-1)<=Q(w,8)
        assert (s**(n+w))**2*b>=16 and b>=4**4
        assert sum(comb(w,k) for k in range((w+1)//2,w+1))>=b//2
        assert 2*(1-t)**(2*b)>=Q(1,8)
        assert 2*w+Q(n,b)+2*w*t<=4*w
    print("   exact tilted endpoint tests, 5 parity-selector scales and integral lower bound 1/2048 passed")



def main():
    certify_constants()
    universal_constants()
    fair_gap_certificate()
    fair_gap_test()
    antichain_test()
    gate_tests()
    orbit_gates()
    count_tests()
    transfer_tests()
    and_limit_tests()
    large_mixed_test()
    composition_test()
    deterministic_and_composition_tests()
    overlap_tests()
    nested_tests()
    predictor_tests()
    monotone_tests()
    codeword_tests()
    xor_formula_tests()
    survival_test()
    adaptive_tests()
    moment_composition_test()
    partition_tests()
    universal_tests()
    graph_tests()
    score_orbits()
    program_tests()
    adaptive_program_tests()
    word_tests()
    repeated_program_test()
    obstruction_test()
    posterior_tests()
    seed = ag_test()
    vats_test(seed)
    biased_edge_tests(seed)
    small_children()
    symmetric_cores()
    matrix_cores(seed[-1],seed[2])
    print(f"PASS  exact arithmetic and outward binary logarithms ({BITS} bits or more)")


if __name__ == '__main__':
    main()

