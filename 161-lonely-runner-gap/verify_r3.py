#!/usr/bin/env python3
"""Round 3 certificate. All proof decisions use integers or fractions."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, lcm, factorial
from bisect import bisect_right

GRID = 1 << 112


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def up(x):
    return F(ceil(x * GRID), GRID)


def down(x):
    return F(floor(x * GRID), GRID)


def power(x, exponent, upper=True):
    x, exponent = F(x), F(exponent)
    assert x >= 0 and exponent >= 0
    a, b = exponent.as_integer_ratio()
    if b == 1:
        return (up if upper else down)(x**a)
    value = x**a
    z = (value.numerator * GRID**b) // value.denominator
    if b == 2:
        k = isqrt(z)
    else:
        k = 1 << ((z.bit_length() + b - 1) // b)
        while k:
            nxt = ((b - 1) * k + z // k**(b - 1)) // b
            if nxt >= k:
                break
            k = nxt
    return F(k + int(upper), GRID)


def sqrt(x):
    return power(x, F(1, 2))


@lru_cache(None)
def log_interval(x):
    x = F(x)
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2)**k:
        k -= 1

    def series(v):
        u = (v - 1) / (v + 1)
        assert 0 <= u <= F(1, 3)
        term, acc = u, F(0)
        for j in range(18):
            acc += down(2 * term / (2*j + 1))
            term = down(term * u*u)
        return acc, up(acc + F(72, GRID) + 2*u**37/(37*(1-u*u)))

    a, b = series(x / F(2)**k)
    c, d = series(F(2))
    return (a+k*c, b+k*d) if k >= 0 else (a+k*d, b+k*c)


def fast_log(x):
    x = F(x)
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2)**k:
        k -= 1
    v = x / F(2)**k
    u = (v-1)/(v+1)
    assert k >= 0 and 0 <= u <= F(1, 3)
    return up(k*log_interval(2)[1] + 2*(u + u**3/3 + u**5/5 + u**7/(7*(1-u*u))))


def primes(n):
    v = bytearray(b'\x01')*(n+1)
    v[:2] = b'\x00\x00'
    for i in range(2, isqrt(n)+1):
        if v[i]:
            v[i*i::i] = bytes(len(v[i*i::i]))
    return [i for i in range(2, n+1) if v[i]]


def d2(t):
    f = t % 1
    return f*(1-f)


def geometry(mix):
    return _geometry(tuple(mix))


@lru_cache(None)
def _geometry(mix):
    """Exact (twice baseline, uniform cap, height slope, product oscillation)."""
    assert sum(w for s, w in mix) == 1 and all(s > 1 and w > 0 for s, w in mix)
    period = lcm(*(s.denominator for s, w in mix))
    points = sorted(set(map(F, range(period+1))) |
                    {F(i)/s for s, w in mix for i in range(int(period*s)+1)})
    mean = sum(w*(s-1) for s, w in mix)
    gain = 2*sum(w*(1-1/s) for s, w in mix) - mean
    vmax, vmin, slope, uniform = F(0), F(0), F(0), F(0)
    for t, end in zip(points, points[1:]):
        value = sum(w*d2(s*t)/s for s, w in mix)-d2(t)
        deriv = 2*(sum(w*floor(s*t) for s, w in mix)-floor(t)-mean*t)
        vmin = min(vmin, value)
        dx = max(0, min(end-t, deriv/(2*mean)))
        vmax = max(vmax, value+deriv*dx-mean*dx*dx)
        slope = max(slope, deriv)
        if t:
            uniform = max(uniform, deriv/(2*t))
    return gain, uniform, slope, vmax-vmin


def pareto_grid(k, low, high):
    knots = [F(i, k) for i in range(low, high+1)]
    tail = [knots[0]/v for v in knots] + [F(0)]
    return [(v, a-b) for v, a, b in zip(knots, tail, tail[1:])]


def elementary_primes():
    """Global psi <= 1.2 x; smoothed Moebius factorial bound above 2^44."""
    coeff = {1:1, 2:-1, 3:-1, 5:-1, 30:1}
    def factorial_slope(cs):
        return sum(-F(v,d)*log_interval(d)[int(v < 0)] for d,v in cs.items())
    # Since a positive coefficient on log needs an upper log, the index is (v < 0).
    assert sum(F(v,d) for d,v in coeff.items()) == 0
    assert all(sum(v*(i//d) for d,v in coeff.items()) >= int(1 <= i < 6)
               for i in range(30))
    c30 = factorial_slope(coeff)*F(6,5)
    assert c30+20*(1+log_interval(32768)[1])**2/32768 < F(6,5)
    events = {}
    for p in primes(32768):
        logp = log_interval(p)[1]
        k = p
        while k <= 32768:
            events[k] = logp
            k *= p
    acc = F(0)
    for k in sorted(events):
        acc += events[k]
        assert acc <= F(6,5)*k

    # Mod-210 comparison, with a much shorter witness.
    c210 = {1:1,2:-1,3:-1,5:-1,7:-1,10:1,14:1,30:1,42:-1,210:-1}
    assert sum(F(v,d) for d,v in c210.items()) == 0
    assert all(sum(v*(i//d) for d,v in c210.items()) >= int(1 <= i < 6)
               for i in range(210))
    assert factorial_slope(c210)*F(6,5) < F(1074,1000)

    D, stop = 4096, 1 << 20
    mu = [1]*(D+1)
    for p in primes(D):
        for j in range(p,D+1,p):
            mu[j] *= -1
        for j in range(p*p,D+1,p*p):
            mu[j] = 0
    vals = {i:mu[i] for i in range(1,D+1) if mu[i]}
    balance = -(D+1)*sum(F(v,d) for d,v in vals.items())
    mass = sum(abs(v) for v in vals.values()) + abs(balance)
    slope = factorial_slope(vals) - balance*log_interval(D+1)[int(balance < 0)]/(D+1)
    # The correction for negative parts of the step function is monotone
    # in minus the balancing coefficient. Bound it on a fine rational mesh.
    c = floor(balance*65536)
    diff = [0]*stop
    for d,v in vals.items():
        for j in range(d,stop,d):
            diff[j] += v
    run, rem, start, deficit = 0, F(0), D, 0
    for n in range(1,stop):
        run += diff[n]
        if n == 2*start:
            rem += F(deficit,65536*start)
            start, deficit = n, 0
        if n >= start:
            deficit = max(deficit, (1-run)*65536-c*(n//(D+1)))
    rem += F(deficit,65536*start)+(1+mass)/stop
    threshold = 1 << 27
    sharp = slope+F(6,5)*rem+mass*(1+2*log_interval(threshold+1)[1])/threshold
    assert sharp < F(1024,1000)
    print('Prime bounds: mod 210 < 1.074 asymptotically; psi(x)/x < 1.024 for x >= 2^27.')


def atom_coefficient(p, r, sigma):
    w = 1/(1-r)
    x = power(F(1,p),1/(1+sigma))
    v = sqrt(x)
    assert 2*x/(1-x) < 1
    k = power(2*v/(1-v),2/w)
    assert k < 1
    t = 1-power(1-k,1/(2*r-1),False)
    for _ in range(32):
        denom = 2*r-(2*r-1)*t-power(t,2*r-1)
        if denom <= 0:
            break
        coeff = up(2/(1-x)*power(2/denom,w))
        nxt = min(t,up(coeff*x))
        if nxt == t:
            break
        t = nxt
    denom = 2*r-(2*r-1)*t-power(t,2*r-1)
    assert denom > 0
    return up(2/(1-x)*power(2/denom,w))


@lru_cache(None)
def prime_groups(P, r, sigma):
    # For p in a block all constants are bounded using its first prime.
    stop = 1 << 20
    ps = primes(stop)
    i = bisect_right(ps,P)
    rel, absolute = F(0), F(0)
    groups = []
    split = 4*P
    while i < len(ps):
        p = ps[i]
        if p > split:
            groups.append((up(rel),up(absolute)))
            rel, absolute = F(0),F(0)
            split *= 4
        j = bisect_right(ps,min(split,p+p//64) if p <= split else p+p//64)
        c = atom_coefficient(p,r,sigma)
        t = up(c*power(F(1,p),1/(1+sigma)))
        rel += (j-i)*power(t,2*r)
        absolute += (j-i)*up(t*t)
        i = j
    c = atom_coefficient(stop,r,sigma)
    def rest(b):
        v = b/(1+sigma)
        assert v > 1
        return up(power(c,b)*F(6,5)*v/(v-1)*power(F(1,stop),v-1)/log_interval(stop)[0])
    groups.append((up(rel+rest(2*r)),up(absolute+rest(2))))
    return tuple(groups)


def prime_tail(P,r,sigma):
    groups=prime_groups(P,r,sigma)
    return tuple(map(sum,zip(*groups)))


@lru_cache(None)
def overflow_weights(P,skip=0):
    both = one = F(1)
    prob_both = prob_one = F(1)
    least_both = least_one = F(0)
    for p in primes(P):
        if p==skip:
            continue
        l = sqrt(F(1,p))
        lower = power(F(1,p),F(1,2),False)
        both = up(both*(1+l)/(1-l))
        one = up(one/(1-l))
        prob_both = up(prob_both/(1+lower))
        least_both += prob_both
        least_one += prob_one
        prob_one = up(prob_one*(1-lower))
    return up(both*least_both),up(one*least_one)


@lru_cache(None)
def euler_bits(P):
    log2lo = log_interval(2)[0]
    total = F(0)
    for p in primes(P):
        l = sqrt(F(1,p))
        total += log_interval((1+l)/(1-l))[1]/log2lo
    return ceil(total*100)/F(100)


def late_sum(j):
    u = sqrt(F(1,2))
    return up(power(F(1,2),F(j,2))*((j+1)/(1-u)+u/(1-u)**2))


def rough(e, improved=True):
    assert e >= 27
    L = log_interval(2)[0]
    prime = F(1024 if improved else 1107,1000)/(e*L)+F(1,2**e)
    # C = sum mu^2/(d phi(d)) < 2; the Selberg weights have l1 norm <= 4z/G.
    harmonic = (e-2)*L+F(1,2)
    sieve = 1/harmonic+1/harmonic**2
    if not improved:
        sieve = 1/((e-7)*L)+F(1,2**14)
    return up(max(prime,sieve))


def packing(P,e,improved=True):
    tau = rough(e,improved)
    tiny = F(1,2**(e//2))
    ax = max(F(1,P),tau+tiny)
    interior = 2*tiny+(tau+F(1,P))**2
    return up(ax),up(interior)


def box_kernel(R):
    return min(4*sqrt(R),2+F(21,5)*fast_log(max(R,F(37,5))))


def schur(R,P,axis,interior):
    j = box_kernel(R)*interior
    i = 2*axis*(1+min(1,sqrt(R/P)))
    return up(min(4*axis+j,(i+j+sqrt((i-j)**2+16*axis*j))/2))


R = F(7,10)
SIGMA = F(1,11)
MIX = (60,61,90)
PARAMETERS = dict(E=109,P=1270,r=R,sigma=SIGMA,extra=8,h=11,m=28,eps=F(1,65))


@lru_cache(None)
def budget_table(mix, L=64, mesh=96):
    gain,c0,cb,cab = geometry(mix)
    first = 6
    end = ceil(cb*L/(first*c0)*mesh)+1
    scale = 1 << 28
    # Uniform-grid cell extrema; the midpoint Lipschitz enclosure also
    # covers knots because G is continuous and G'(t) is odd by reflection.
    lower, upper = [], []
    for i in range(end):
        x = F(2*i+1,2*mesh)
        g = sum(w*d2(s*x)/s for s,w in mix)-d2(x)
        lower.append(floor(scale*(g-cb/(2*mesh))))
        upper.append(ceil(scale*(g+cb/(2*mesh))))
    height,area = [0]*L,[0]*L
    da,db=c0.as_integer_ratio()
    a,b=(cb*mesh*L/c0).as_integer_ratio()
    for i in range(end):
        top=(i+1)**2
        for j in range(i+1):
            # Also impose the height inequality on the cell's lower height.
            level=min(L-1,a//(b*(i+j))) if i+j else L-1
            if level<first:break
            gap=upper[i]-lower[j]
            if gap<0:continue
            low=i*i-(j+1)**2
            if low>0:
                level=min(level,gap*mesh*mesh*L*db//(scale*low*da))
            if level>=first:
                height[level]=max(height[level],i+j+2)
                area[level]=max(area[level],top-j*j)
    for k in reversed(range(first,L-1)):
        height[k]=max(height[k],height[k+1])
        area[k]=max(area[k],area[k+1])
    out=[]
    for k in range(L):
        hi=c0*(k+1)/L
        out.append((cb,cab) if k<first else
                   (min(cb,hi*height[k]/mesh),min(cab,hi*area[k]/mesh**2)))
    assert all(v>0 and w>0 for v,w in out)
    return out



def certificate(E,P,r,sigma,extra,h,m,eps,mix=MIX,improved=True,N=2048,tail_override=None,adaptive=True,fix=0,unordered_prefix=False):
    q = (1+sigma)/(1-r)
    if isinstance(mix,tuple):
        mix = pareto_grid(*mix)
    gain,c0,cb,cab = geometry(mix)
    rel,ab = prime_tail(P,r,sigma) if tail_override is None else tail_override
    groups = prime_groups(P,r,sigma) if tail_override is None else ((rel,ab),)
    def density_witness(epsilon,exponent):
        assert sum(u for u,v in groups)<1-epsilon
        switches = [F(1)]+[v/u for u,v in groups]
        return min((1-epsilon-sum(min(u,v/y) for u,v in groups))/power(y,exponent) for y in switches)
    harm = density_witness(eps,q/2-1)
    early = density_witness(0,q/2-1-sigma/2)
    ax,interior = packing(P,E-2*h,improved)
    axm,interiorm = packing(P,E-2*m,improved)
    B = E-1
    full,one = overflow_weights(P,fix)
    k = E//2
    third = late_sum(m-1)
    axt, it = packing(P,E-k-2,improved)
    residual = late_sum(k-1)+power(F(1,2),F(B,2))*full+(B+1)*power(F(1,2),F(B-1,2))*one
    if unordered_prefix:
        residual = late_sum(k-1)+power(2,euler_bits(P))*late_sum(B-(P-1).bit_length()-2)
    fixing=F(1)
    if fix:
        assert fix in primes(P)
        w0=1/(1-r)
        l=power(F(1,fix),w0/(2*q))
        fixing=power((1+l)/(1-l),q/w0)
    middle = power(F(1,2),F(h,2))
    assert ax <= min(axm,axt) and 0 < 2*ax/(1+6*ax) < 1
    lower = gain-F(2,2**(E+extra))-2*c0/F(2**extra)
    # The Fourier coefficient at the least speed forces n > 0.49 J.
    # Raising the whole inequality avoids underflow on the dyadic grid.
    boot = 2*ax/(1+6*ax)
    base = boot*early/harm
    assert E+extra>=8
    nmin=F(49,100)*2**(E+extra)
    small_rho=F(1,2**24)
    assert power(small_rho,q-2)<(boot*(1-rel)/harm)**2
    unit_budget=eps-1/(nmin*small_rho)
    assert unit_budget>0
    card_ok = nmin**sigma.numerator * base**(2*sigma.denominator) > (1/unit_budget)**sigma.numerator
    limits = budget_table(tuple(mix)) if adaptive else [(cb,cab)]
    assert N % len(limits) == 0
    acc = F(1)
    for i in range(1,N):
        t = c0*i/N
        local_b,local_ab = limits[i*len(limits)//N]
        ratio = local_b*local_b/(local_ab*t)
        coeff = schur(ratio,P,ax,interior) + middle*schur(2**h*ratio,P,axm,interiorm)
        coeff += third*schur(ratio,P,axt,it)+residual*box_kernel(ratio)
        acc += min(1,power(up(fixing*sqrt(local_ab/t)*coeff/harm),2/q))
    integral = up(c0*acc/N)
    return integral,lower,card_ok,(rel,ab,harm,early,ax,interior,residual)


def sparse(x, a, b, w, pareto, split=None):
    A2 = 1+w+w*w/3
    if pareto:
        mean_lo = (b*log_interval(b)[0]-a*log_interval(a)[1])/(b-a)-1
        mean_hi = (b*log_interval(b)[1]-a*log_interval(a)[0])/(b-a)-1
        gain = 1-1/(a*b)
        cap = 1-mean_lo
        variation = 1+b/((b-a)*a*a)
    else:
        mean_hi = (a+b)/2-1
        gain = 2*(1-log_interval(b/a)[1]/(b-a))
        cap = a-mean_hi
        variation = 1/(b-a)
    far = max(F(1,128),((1+w)/w+variation)/(2*63*64))
    if split is not None:
        y0=w*(64-split)*x/2
        constant=w*(1+variation)/4
        far=F(1,128)/split
        cells=8192
        for i in range(cells):
            y=y0+F(i,cells)
            numerator=min(F(1,4),d2(y)+F(1,cells))+constant
            far=max(far,x*numerator/(y*max(64,2*y/(w*x)-split)))
    assert 1 <= a < b < 2*a and b <= 2 and x*(1+w)*b < 2
    assert A2*x*x*cap > far
    return (gain-(mean_hi+cap/32)*A2*x*x-F(31,32)*far)/2


def auxiliary_checks():
    # Bound the convergent product after prime 31.
    # The integer tail contributes at most exp(1/32) <= 32/31.
    c=F(32,31)
    for p in primes(32):
        c *= 1+F(1,p*(p-1))
    assert c<2
    assert sum(F(2**j,factorial(j)) for j in range(12))+F(2**12,factorial(12))/(1-F(2,13))<F(37,5)
    for s in [F(4,3),F(5,4),F(7,5),F(8,5),F(3,2),F(5,3)]:
        assert geometry([(s,F(1))])[1] == 1
    mass=sparse(F(1),F(33,25),F(149,100),F(17,1000),False)
    gap=sparse(F(11842,10000),F(29,25),F(31,25),F(1,50),True)
    assert mass > F(629,10000) and gap > 0
    strong_mass=sparse(F(1),F(263,200),F(37,25),F(13,500),False,F(2))
    strong_gap=sparse(F(119018,100000),F(23,20),F(247,200),F(1,40),True,F(5,2))
    assert strong_mass>F(630289,10**7) and strong_gap>F(986,10**9)
    return mass,gap,strong_mass,strong_gap


def joint_bound(p,r,q):
    lam=power(F(1,p),1/q)
    c=2*(1-power(F(1,2),2*r-1))
    def crossing(s):
        a=1/(1+1/(2*s)-r)
        return up(2*lam/power(1-power(lam,a),2/a,False))
    return up(crossing(F(1))+power(crossing(2*r)/c,2*r))



def main():
    elementary_primes()
    sparse_values=auxiliary_checks()
    q=(1+SIGMA)/(1-R)
    assert q==F(40,11)
    assert [ceil(joint_bound(p,R,q)*1000) for p in (2,3,5,37,67,127)]==[90325,39350,19611,4149,3011,2202]
    print('Sparse strict lower bounds (billionths):', [floor(x*10**9) for x in sparse_values],flush=True)

    def evaluate(label,**edits):
        args={**PARAMETERS,**edits}
        integral,lower,card,details=certificate(**args)
        print(label, 'layer upper',ceil(integral*10**6),'available lower',floor(lower*10**6),
              'cardinality',card,flush=True)
        return integral,lower,card,details

    integral,lower,card,details=evaluate('R3')
    assert integral < F(146588,10**6) < F(146684,10**6) < lower and card
    T1,T2,H,Hprime,axis,interior,overflow=details
    assert T1 < F(980442,10**6) and T2 < F(32951,10**6)
    assert H > F(951664,10**6) and Hprime > F(967049,10**6)
    assert floor(1/axis)==58 and interior < F(320436,10**9) and overflow < F(239970,10**9)
    print('Large-prime bands (upper millionths):',
          [(ceil(a*10**6),ceil(b*10**6)) for a,b in prime_groups(PARAMETERS['P'],R,SIGMA)])
    print('T1,T2 (upper millionths):',ceil(T1*10**6),ceil(T2*10**6))
    print('H,H-prime (lower millionths):',floor(H*10**6),floor(Hprime*10**6))
    print('Near-axis D:',floor(1/axis),'interior upper billionths:',ceil(interior*10**9),
          'last coefficient upper billionths:',ceil(overflow*10**9))
    print('Mixture A,c0,cb,cab (floor/ceil millionths):',
          [(floor(v*10**6),ceil(v*10**6)) for v in geometry(pareto_grid(*MIX))],flush=True)
    evaluate('Single dilation 3/2',mix=[(F(3,2),F(1))])
    evaluate('Two dilations',mix=[(F(5,4),F(3,16)),(F(3,2),F(13,16))])
    evaluate('Three global caps only',adaptive=False)
    evaluate('Older rough sieve',improved=False)
    evaluate('Unordered prefix bound',unordered_prefix=True)
    evaluate('Pool prime bands',tail_override=(T1,T2))
    evaluate('Higher cutoff',P=2048)
    for p in (2,3,5,37,67,127):
        evaluate('Fix prime '+str(p),fix=p)
    alternate=prime_tail(PARAMETERS['P'],R,F(1,10))
    print('sigma=1/10, q=11/3 at the same cutoff: relative tail upper millionths',
          ceil(alternate[0]*10**6),flush=True)
    assert alternate[0] >= 1-PARAMETERS['eps']
    assert 2**43-4>43_600_000_011>912>PARAMETERS['E']+PARAMETERS['extra']
    print('PASS: universal exponent',PARAMETERS['E']+PARAMETERS['extra'],'sparse relative gap > 0.19018',flush=True)


if __name__=='__main__':
    main()
