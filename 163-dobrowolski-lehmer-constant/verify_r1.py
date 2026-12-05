"""Reproduce the all-degree bound with Python standard-library integer arithmetic."""
from array import array
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, factorial
import argparse

U = 10**16
TARGET = 59523538 * U // 100000000
MEASURE_TARGET = 59800596 * U // 100000000


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def up(n, d):
    return -(-n // d)


def core_log(n, d):
    # 1 <= n/d <= 2. Bound the first 24 terms of 2 atanh(t).
    a = (n-d)*U//(n+d)
    b = up((n-d)*U, n+d)
    low, high = a, b
    low_sum = high_sum = 0
    for j in range(24):
        low_sum += 2*low//(2*j+1)
        high_sum += up(2*high, 2*j+1)
        low = low*a*a//(U*U)
        high = up(high*b*b, U*U)
    # The unrounded tail <= 2*(1/3)^49 / (49*(1-1/9)) < 1/U.
    return low_sum, high_sum+1


LOG2 = core_log(2, 1)


@lru_cache(maxsize=24000)
def ln(n, d=1):
    if n <= 0 or d <= 0:
        raise ValueError("logarithm domain")
    if n < d:
        lo, hi = ln(d, n)
        return -hi, -lo
    e = n.bit_length()-d.bit_length()
    if n < d << e:
        e -= 1
    lo, hi = core_log(n, d << e)
    return lo+e*LOG2[0], hi+e*LOG2[1]


def sieve(limit):
    bits = bytearray(b'\x01')*(limit+1)
    bits[:2] = b'\x00\x00'
    for i in range(2, isqrt(limit)+1):
        if bits[i]:
            bits[i*i::i] = bytes((limit-i*i)//i+1)
    return array('I', (i for i in range(limit+1) if bits[i]))


class PrimeSums:
    """The theta prefix is a lower bound, with consecutive primes grouped after 512."""
    def __init__(self, primes):
        self.primes = primes
        self.sums = array('Q', [0])
        self.theta = [0]
        self.block_log = []
        running = gain = 0
        for offset in range(0, len(primes), 64):
            block = primes[offset:offset+64]
            h = ln(block[0])[0]
            self.block_log.append(h)
            for p in block:
                running += p
                self.sums.append(running)
            gain += sum(ln(p)[0] for p in block) if offset < 512 else h*len(block)
            self.theta.append(gain)

    def gain(self, s):
        b, r = divmod(s, 64)
        if not r:
            return self.theta[b]
        if s <= 512:
            return self.theta[b]+sum(ln(p)[0] for p in self.primes[64*b:s])
        return self.theta[b]+r*self.block_log[b]


@lru_cache(None)
def log_h(r):
    # (2j)!/j! increases by the factor 2(2j+1) at j+1.
    v = total = 0
    for j in range(r):
        total += ln(2*j+1)[0]+2*v
        v += ln(2*(2*j+1))[0]
    return total


def witness(k, others, primes):
    s = k + sum(others)
    h = k + sum(p*r for p, r in zip(primes, others))
    q = k*k + sum(r*r for r in others)
    gain = sum(r*ln(p)[0] for p, r in zip(primes, others))
    intercept = 2*k*gain + log_h(k)+sum(log_h(r) for r in others)-q*ln(s)[1]
    return intercept, q, 2*s*h


def simple_witness(k, first, last, tab):
    m = last-first
    s, q = k+m, k*k+m
    # Subtract exact-term lower bounds from the same lower-bound prefix.
    gain = tab.gain(last)-tab.gain(first)
    h = k+tab.sums[last]-tab.sums[first]
    return 2*k*gain + (log_h(k) if k <= 120 else 0)-q*ln(s)[1], q, 2*s*h


@lru_cache(maxsize=24000)
def disc_floor(a):
    # x=log d >= a/U. The function (2+3x)e^-x decreases for x >= 1/3.
    a = min(a, 25*U)
    term = total = U
    for j in range(1, 45):
        term = term*a//(j*U)
        total += term
    return max(0, U+ln(314,100)[0]-up((2*U+3*a)*U, total))


@lru_cache(maxsize=24000)
def profile_upper(a):
    # A monotone majorant absorbs any drop in degree under descent.
    if a < 3*U:
        return U//20
    h = ln(a,U)[1]
    return up(U*h**3, a**3)


def coefficient(w, a, b, delta=None):
    if delta is None:
        delta = disc_floor(a)
    k0, q, den = w
    value = (k0+q*(delta-b))//den
    return value*U//profile_upper(a)


def make_bank(tab):
    rows = [list(map(int, line.split())) for line in PROFILE_DATA.splitlines()]
    require(len(rows) == 73, 'profile count')
    bank = []
    for row in rows:
        require(all(type(i) is int and i >= 0 for i in row) and row[0]>0
                and 1<len(row)<=len(tab.primes)+1, 'profile multiplicities')
        bank.append(witness(row[0], row[1:], tab.primes))
    return bank


def low_coef(a, b, bank):
    i = max(0, min(len(bank)-1, (4*a)//U-8))
    ds = disc_floor(a)
    return max(coefficient(w,a,b,ds) for w in bank[max(0,i-3):i+5])


def companion(c,a):
    B = profile_upper(a)
    z = c*B//U
    return (z+z*z//(2*U)+z**3//(6*U**2)+z**4//(24*U**3))*U//B


def low_range(bank):
    # Disjoint intervals in log d. Split more finely near the minimum.
    a = U//2
    lows = []
    while a < 20*U:
        b = a + (U//4000 if 7*U <= a < 11*U else U//200)
        b = min(b, 20*U)
        c = low_coef(a,b,bank)
        if c < 59524*U//100000 or companion(c,a) < 59801*U//100000:
            # Every such interval lies within this integer enumeration, verified by logs.
            require(ln(4000)[1] < a and b < ln(10000)[0], 'bottleneck enclosure')
        else:
            require(c > TARGET and companion(c,a)>MEASURE_TARGET, 'finite low')
        lows.append((c,a,b))
        a = b
    smallest = measure_smallest = None
    for d in range(4000,10001,2):
        a,b = ln(d)
        ds = disc_floor(a)
        c = max(coefficient(w,a,b,ds) for w in bank)
        require(c > TARGET, ('degree bottleneck', d, c))
        m = companion(c,a)
        require(m > MEASURE_TARGET, ('companion degree',d,m))
        smallest = min(smallest or (c,d), (c,d))
        measure_smallest = min(measure_smallest or (m,d), (m,d))
    require(smallest[0]<59524*U//100000, 'isolate weakest degree')
    require(measure_smallest[0]<59801*U//100000, 'companion isolation')
    print('Weakest companion degree',measure_smallest[1], 'certified',decimal_string(measure_smallest[0]))
    print('Weakest integer degree',smallest[1], 'certified',decimal_string(smallest[0]))
    return min(lows), len(lows)


def medium_coef(a,b,tab,bank):
    t = a*U//ln(a,U)[1]
    cand = [coefficient(bank[-1],a,b)]
    for factor in (7,9,11,13,16,20,25):
        last = max(2, factor*t*t//(10*U*U))
        if last >= len(tab.primes):
            continue
        for first in (0, 3, 5, max(0, last//15)):
            for mul in (10,13,16,19,22,25):
                k = max(1, (mul*t+5*U)//(10*U))
                w = simple_witness(k,first,last,tab)
                cand.append(coefficient(w,a,b))
    return max(cand)


def medium_range(tab,bank):
    # Exact prime sums and witnesses for all real 20 <= log d <= 8192.
    a = 20*U
    lows = []
    while a < 8192*U:
        b = min(8192*U, a + a//200)
        c = medium_coef(a,b,tab,bank)
        require(c > MEASURE_TARGET, ('finite medium', a, c))
        lows.append((c,a,b))
        a = b
    return min(lows),len(lows)


def decimal_string(n):
    return f'{n//U}.{n%U:016d}'


def show(label, item):
    (c,a,b), count=item
    print(label, count, 'intervals; minimum certified coefficient', decimal_string(c),
          'on log-degree interval', decimal_string(a), decimal_string(b))


def tail(tab):
    # Numerical endpoints of elementary estimates derived in the report.
    l = lambda n,d=1: F(ln(n,d)[0], U)
    h = lambda n,d=1: F(ln(n,d)[1], U)
    require(2*U*9 < 49*8*3**49, 'log remainder')
    require(1+sum(F(3**i,factorial(i)) for i in range(1,10)) > 20, 'e^3')
    # Alternating arctan series in Machin's identity.
    atan5 = sum(F((-1)**i, (2*i+1)*5**(2*i+1)) for i in range(6))
    require(16*atan5-4*F(1,239)>F(314,100), 'pi')
    A = l(2)/2 + l(3)/3 + l(5)/5 - h(30)/30
    require(A>F(92,100) and h(2)<F(7,10) and l(2)>F(2,3),'Chebyshev constants')
    require(all((n-n//2-n//3-n//5+n//30) in (0,1) for n in range(30)),
            'Chebyshev weight')
    require(F(5,10**6)*(1+h(10**6))+F(2,1000)+2*h(10**6)/(l(2)*10**4)<F(2,100),
            'theta error')
    require(h(10**6)/1000+F(14,10)*(1+4/l(10**6))<2, 'upper prime count')
    # Ratios at every small prime; also certify the finite part of the upper p_i estimate.
    for i,p in enumerate(tab.primes,1):
        if p>=10**6 and i>100000:
            break
        if p<10**6:
            # use log i <= log(2^k); a coarser sufficient check
            require(2*p*U >= i*i.bit_length()*LOG2[1], 'small lower prime')
        if i<=100000:
            require(p<=16*i, 'small upper prime')
    require(l(100000)>11 and h(100000)<12 and h(12)<F(5,2),'prime threshold')
    require(h(118,100)+h(1*11+3,11)<F(1,2), 'upper inverse')
    require(F(9,10)*F(118,100)>1+F(1,22),'upper coefficient')
    require(F(118,100)*100000*11>10**6, 'Chebyshev applicability')
    require(l(700000)>13 and l(13)>F(5,2) and F(118,100)*(13+F(5,2))>16,
            'initial indices')
    require(1+h(2)+F(2,13)+F(4,800)<F(19,10),'theta prefix')
    require(h(700000)<14 and h(14)<4 and 800**2<700000, 'theta prefix endpoint')
    require(l(8192)>9 and h(7200)<9 and h(10)<F(231,100), 'tail threshold')
    require(F(11,10)*800**2>=700000,'sample size')
    # Uniform tail over y=log log d >=9. Intervals end at infinity.
    floors = []
    for lo,hi in [(9,10),(10,12),(12,16),(16,None)]:
        vmin = 2-2*h(lo)/lo
        sg = l(11,10)+l(vmin.numerator,vmin.denominator)
        theta = 2-(h(lo)+F(19,10)-sg)/lo
        end = 2 if hi is None else 2-(l(hi)-h(111,100)-h(2))/hi
        a,b = F(1602,1000), F(1101,1000)
        gain = F(16,10)*F(11,10)*theta-(a*a+b)*(1+F(3,800))/2
        cost=(b+a/800)*(F(591,1000)*b*b*end+F(1,100000))
        require(gain/cost>F(MEASURE_TARGET,U), ('infinite tail',lo,gain/cost))
        floors.append((lo,int(gain/cost*U)))
        print('tail y >=',lo,'to',hi,'certified', decimal_string(int(gain/cost*U)))

    return floors


def schur_certificate():
    # Matrices have been normalized to diagonal one. The entries u,v,h,w
    # are Taylor coefficients of g and hence have modulus <= M < 2.
    early = [[165124,-250025,271271,-218786],
             [296863,71161,202139,393338],
             [296863,71161,-202139,-393338],
             [165124,-250025,-271271,218786]]
    late = [[320736,104149,-424885],[213063,495319,282245],[],
            [239746,-420729,317592]]
    for short, vectors in [(True,early),(False,late)]:
        def score(t):
            u,v,h,w=t
            if short:
                f=[[1,0,0,0],[h,1,0,0],[u+1,w,1,0],[v+h+1,u+1,h,1]]
                g=[[1,0,0,0],[h,1,0,0],[u,w,1,0],[v,u,h,1]]
            else:
                f=[[1,0,0],[u+1,1,0],[v+u,u+1,1]]
                g=[[1,0,0],[u,1,0],[v,u,1]]
            return sum(sign*sum(a[i]*a[j]*mat[i][-1-j]
                                 for i in range(len(a)) for j in range(len(a)))
                       for a,sign,mat in zip(vectors,(-1,1,-1,1),(f,f,g,g)))
        origin=[0]*4
        constant=score(origin)
        residual=0
        for i in range(4):
            t=origin.copy()
            t[i]=1
            residual+=abs(score(t)-constant)
        denominator=sum(z*z for a in vectors for z in a)
        require(250*(constant-2*residual)>331*denominator, 'Schur dual')
    require(ln(331,250)[0]*100>28*U, 'nonreciprocal height')
    print('Nonreciprocal certificate passed: M > 331/250')


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--degrees', nargs=2,type=int,metavar=('FIRST','LAST'))
    args=parser.parse_args()
    tab=PrimeSums(sieve(17_000_000))
    bank=make_bank(tab)
    schur_certificate()
    tail_floors = tail(tab)
    show('Finite low',low_range(bank))
    show('Finite medium',medium_range(tab,bank))
    if args.degrees:
        first,last=args.degrees
        require(2<=first<=last,'degree range')
        for d in range(first,last+1):
            a,b=ln(d)
            if d%2:
                floor = ln(331,250)[0]*U//profile_upper(a)
            elif b <= 20*U:
                floor = max(coefficient(w,a,b) for w in bank)
            elif a < 8192*U:
                floor = medium_coef(a,b,tab,bank)
            else:
                y = ln(a,U)[0]
                floor = max(c for lo,c in tail_floors if lo*U<=y)
            print(d,decimal_string(floor),decimal_string(companion(floor,a)))
    print('PASS all degrees. log M coefficient', F(TARGET,U), 'M-1 coefficient', F(MEASURE_TARGET,U))


# Each line contains r_1 followed by the multiplicities of consecutive primes.
PROFILE_DATA = """534 0 0 40 74 100 96 73 57 25
524 0 0 39 72 98 96 76 62 32
512 0 0 38 70 96 96 79 67 39 2
500 0 0 36 67 93 94 82 71 46 10 1
488 0 0 34 63 89 91 82 74 52 18 8
475 0 0 32 59 85 88 82 76 58 27 17
462 0 0 31 56 81 85 82 77 62 35 26 2
449 0 0 29 53 77 82 81 77 65 42 34 10
437 0 0 27 50 73 78 79 76 67 48 41 19 5
426 0 0 25 46 69 74 76 74 68 52 45 26 13 7
415 0 0 23 43 64 70 73 72 67 54 49 32 20 14 4
405 0 0 21 40 61 66 70 70 66 56 51 37 26 21 11
395 0 0 20 37 57 62 67 67 65 57 53 40 31 27 17 4
385 0 0 19 35 54 59 64 65 64 57 54 43 35 31 23 10
377 0 0 17 33 51 56 62 62 62 57 54 45 38 35 27 16 5 2
368 0 0 16 31 48 53 59 60 60 56 54 47 41 38 31 21 11 7
360 0 0 15 29 46 51 56 58 58 55 54 47 42 40 34 25 15 12 4
353 0 0 14 27 43 48 54 55 56 54 53 48 43 41 36 28 19 17 8 3 1
346 0 0 13 25 41 45 51 53 54 53 52 47 44 42 37 30 23 20 12 7 5
339 0 0 12 24 39 43 49 50 52 51 51 47 44 42 38 32 25 23 16 11 9 2
333 0 0 11 22 36 41 47 48 50 50 49 46 44 42 39 33 27 25 19 15 13 6 2
327 0 0 10 21 35 39 45 46 48 49 48 46 44 42 39 34 29 27 21 18 16 10 6 1
321 0 0 10 20 33 37 43 44 47 47 47 45 43 42 40 35 30 29 24 20 18 13 9 4
315 0 0 9 19 32 36 41 43 45 46 46 44 43 42 40 36 32 30 25 22 20 15 12 7 1
310 0 0 9 18 30 34 39 41 43 45 45 43 42 41 39 36 32 31 27 24 22 18 15 10 4 1
304 0 0 8 17 29 33 38 40 42 43 43 42 41 41 39 36 33 32 28 25 24 20 17 12 7 4 3
300 0 0 8 16 27 31 36 38 40 42 42 41 40 40 39 36 33 32 29 26 25 21 18 14 9 7 5 3 1
295 0 0 7 15 26 30 35 36 39 40 41 40 40 39 38 36 33 32 29 27 26 22 20 16 11 9 8 5 4 2
291 0 0 7 15 25 28 33 35 37 39 39 39 39 38 37 35 33 32 29 27 26 23 21 18 13 11 10 7 6 4
286 0 0 6 14 24 27 32 34 36 38 38 38 38 38 37 35 33 32 30 28 27 24 22 19 15 13 12 9 8 6
282 0 0 6 14 23 26 31 33 35 37 37 37 37 37 36 35 33 32 30 28 27 25 23 20 16 14 13 11 10 8 1
278 0 0 6 13 22 25 30 32 34 36 36 37 36 36 36 34 33 32 30 29 28 25 24 21 17 16 15 13 12 10 3 2
274 0 0 6 12 21 24 29 30 33 35 35 36 36 35 35 34 32 32 30 29 28 26 24 22 19 17 16 14 13 12 5 4 1
270 0 0 5 12 21 24 28 29 32 34 34 35 35 35 34 33 32 32 30 29 28 26 25 23 19 18 17 15 15 13 7 5 3 2
267 0 0 5 12 20 23 27 29 31 33 33 34 34 34 34 33 32 31 30 29 28 26 25 23 20 19 18 16 16 14 9 7 5 4
263 0 0 5 11 19 22 26 28 30 32 32 33 33 33 33 32 31 31 30 29 28 27 25 23 21 19 19 17 17 15 10 9 6 6 2 1
260 0 0 5 11 19 21 25 27 29 31 32 32 33 33 32 32 31 31 29 29 28 27 25 24 21 20 19 18 17 16 11 10 8 7 4 3 1
257 0 0 4 10 18 21 24 26 28 30 31 32 32 32 32 31 31 30 29 28 28 27 26 24 22 21 20 19 18 17 12 11 9 8 5 5 3 1
254 0 0 4 10 17 20 24 25 27 29 30 31 31 31 31 31 30 30 29 28 28 26 26 24 22 21 20 19 19 18 13 12 10 10 7 6 4 2 1
251 0 0 4 9 17 19 23 24 26 29 29 30 30 30 30 30 30 29 29 28 28 26 26 24 22 21 21 20 19 18 14 13 11 11 8 7 5 4 3 1
248 0 0 4 9 16 19 22 24 26 28 28 29 30 30 30 30 29 29 28 28 27 26 25 24 22 22 21 20 20 19 15 14 12 12 9 8 7 5 4 2 1
245 0 0 4 9 16 18 22 23 25 27 28 29 29 29 29 29 29 28 28 27 27 26 25 24 23 22 21 20 20 19 16 15 13 13 10 9 8 6 5 4 2 1
242 0 0 3 8 15 17 21 22 24 26 27 28 28 28 29 28 28 28 27 27 27 26 25 24 23 22 21 21 20 19 16 15 14 13 11 10 9 7 6 5 3 3
240 0 0 3 8 15 17 20 22 24 26 26 27 28 28 28 28 28 28 27 27 26 26 25 24 23 22 22 21 20 20 17 16 14 14 12 11 10 8 7 6 4 4 2 1
237 0 0 3 8 14 16 20 21 23 25 25 27 27 27 27 27 27 27 27 26 26 25 25 24 23 22 22 21 20 20 17 16 15 14 12 12 10 9 8 7 5 5 3 2 1 1
235 0 0 3 7 14 16 19 20 22 24 25 26 26 26 27 27 27 27 26 26 26 25 25 24 23 22 22 21 21 20 17 16 15 15 13 12 11 10 9 8 6 6 4 3 3 2
232 0 0 3 7 13 15 19 20 22 24 24 25 26 26 26 26 26 26 26 25 25 25 24 24 22 22 22 21 21 20 18 17 16 15 13 13 12 11 10 9 7 7 5 4 4 3 1
230 0 0 3 7 13 15 18 19 21 23 24 25 25 25 26 26 26 26 25 25 25 24 24 23 22 22 22 21 21 20 18 17 16 16 14 13 12 11 10 9 8 8 6 5 5 4 2
227 0 0 2 7 12 15 18 19 21 23 23 24 25 25 25 25 25 25 25 25 25 24 24 23 22 22 22 21 21 20 18 17 16 16 14 14 13 12 11 10 9 8 7 6 5 5 3 1
225 0 0 2 7 12 14 17 18 20 22 23 24 24 24 25 25 25 25 25 24 24 24 24 23 22 22 21 21 21 20 18 18 17 16 15 14 13 12 12 11 10 9 7 7 6 6 4 2 1 1
223 0 0 2 6 12 14 17 18 20 22 22 23 24 24 24 24 24 24 24 24 24 24 23 23 22 22 21 21 21 20 18 18 17 16 15 15 14 13 12 11 10 10 8 8 7 7 5 3 2 2 1
221 0 0 2 6 11 13 16 17 19 21 21 23 23 23 24 24 24 24 24 24 24 23 23 23 22 21 21 21 21 20 18 18 17 17 15 15 14 13 13 12 11 10 9 8 8 7 5 3 3 2 2 1 1
219 0 0 2 6 11 13 16 17 19 20 21 22 23 23 23 23 24 24 23 23 23 23 23 22 22 21 21 21 20 20 18 18 17 17 15 15 14 13 13 12 11 11 9 9 8 8 6 4 4 3 3 2 1
217 0 0 2 6 11 13 15 16 18 20 20 22 22 22 23 23 23 23 23 23 23 23 22 22 21 21 21 20 20 20 18 18 17 17 16 15 15 14 13 12 12 11 10 9 9 9 7 5 4 4 4 3 2 1
215 0 0 2 6 10 12 15 16 18 20 20 21 22 22 22 23 23 23 23 23 23 22 22 22 21 21 21 20 20 20 18 18 17 17 16 16 15 14 13 13 12 12 10 10 9 9 7 6 5 5 4 3 3 2 1
213 0 0 2 5 10 12 15 16 17 19 20 21 21 21 22 22 22 22 22 22 22 22 22 21 21 21 21 20 20 20 18 18 17 17 16 16 15 14 14 13 12 12 11 10 10 10 8 6 6 6 5 4 4 2 2 1
211 0 0 2 5 10 12 14 15 17 19 19 20 21 21 21 22 22 22 22 22 22 22 22 21 21 20 20 20 20 20 18 18 17 17 16 16 15 14 14 13 13 12 11 11 10 10 8 7 6 6 6 5 5 3 2 2 1 1
209 0 0 2 5 10 11 14 15 16 18 19 20 20 21 21 21 21 21 22 22 21 21 21 21 21 20 20 20 20 19 18 18 17 17 16 16 15 15 14 13 13 13 11 11 11 10 9 7 7 7 6 5 5 4 3 2 2 1 1
207 0 0 1 5 9 11 13 14 16 18 18 19 20 20 20 21 21 21 21 21 21 21 21 21 20 20 20 20 20 19 18 18 17 17 16 16 15 15 14 14 13 13 12 11 11 11 9 8 7 7 7 6 6 4 4 3 2 2 1 1 1
205 0 0 1 5 9 11 13 14 16 17 18 19 19 20 20 20 21 21 21 21 21 21 21 20 20 20 20 19 19 19 18 18 17 17 16 16 15 15 14 14 13 13 12 12 11 11 10 8 8 8 7 6 6 5 4 4 3 3 2 2 1
204 0 0 1 5 9 10 13 14 15 17 17 19 19 19 20 20 20 20 20 20 20 20 20 20 20 20 19 19 19 19 18 18 17 17 16 16 15 15 14 14 13 13 12 12 11 11 10 9 8 8 8 7 7 6 5 4 4 3 3 2 2 1
202 0 0 1 4 9 10 13 13 15 17 17 18 19 19 19 20 20 20 20 20 20 20 20 20 20 19 19 19 19 19 18 18 17 17 16 16 15 15 15 14 13 13 12 12 12 12 10 9 9 8 8 7 7 6 5 5 4 4 3 3 3 2
200 0 0 1 4 8 10 12 13 15 16 17 18 18 19 19 19 20 20 20 20 20 20 20 20 19 19 19 19 19 19 18 17 17 17 16 16 15 15 15 14 14 13 12 12 12 12 11 9 9 9 8 8 8 7 6 5 5 4 4 3 3 2 1
199 0 0 1 4 8 10 12 13 14 16 16 17 18 18 19 19 19 19 19 20 20 19 19 19 19 19 19 19 19 18 18 17 17 17 16 16 15 15 15 14 14 14 13 12 12 12 11 10 9 9 9 8 8 7 6 6 5 5 4 4 4 3 1 1 1
197 0 0 1 4 8 9 12 13 14 16 16 17 18 18 18 19 19 19 19 19 19 19 19 19 19 19 19 18 18 18 17 17 17 17 16 16 15 15 15 14 14 14 13 13 12 12 11 10 10 9 9 8 8 7 7 6 6 5 5 4 4 3 2 2 1 1
195 0 0 1 4 8 9 11 12 14 15 16 17 17 18 18 18 19 19 19 19 19 19 19 19 19 18 18 18 18 18 17 17 17 17 16 16 15 15 15 14 14 14 13 13 12 12 11 10 10 10 9 9 9 8 7 7 6 6 5 5 5 4 3 2 2 2
194 0 0 1 4 8 9 11 12 13 15 15 16 17 17 18 18 18 18 19 19 19 19 19 19 18 18 18 18 18 18 17 17 17 17 16 16 15 15 15 14 14 14 13 13 13 12 11 10 10 10 10 9 9 8 8 7 6 6 6 5 5 4 3 3 3 2 1
192 0 0 1 4 8 9 11 12 13 15 15 16 17 17 17 18 18 18 18 18 18 18 18 18 18 18 18 18 18 18 17 17 17 16 16 16 15 15 15 14 14 14 13 13 13 12 12 11 10 10 10 9 9 8 8 7 7 7 6 6 6 5 4 3 3 3 1 1
191 0 0 1 4 7 9 11 12 13 14 15 16 16 17 17 17 18 18 18 18 18 18 18 18 18 18 18 18 18 18 17 17 16 16 16 16 15 15 15 14 14 14 13 13 13 13 12 11 11 10 10 10 9 9 8 8 7 7 7 6 6 5 4 4 4 3 2 2
189 0 0 1 4 7 9 11 11 13 14 15 16 16 16 17 17 17 18 18 18 18 18 18 18 18 18 18 18 17 17 17 17 16 16 16 16 15 15 15 14 14 14 13 13 13 13 12 11 11 11 10 10 10 9 8 8 8 7 7 7 6 6 4 4 4 4 3 2
188 0 0 1 4 7 8 10 11 13 14 14 15 16 16 16 17 17 17 18 18 18 18 18 18 18 18 17 17 17 17 17 17 16 16 16 16 15 15 15 14 14 14 13 13 13 13 12 11 11 11 10 10 10 9 9 8 8 8 7 7 7 6 5 5 4 4 3 3
186 0 0 1 3 7 8 10 11 12 14 14 15 16 16 16 17 17 17 17 17 17 17 18 17 17 17 17 17 17 17 17 16 16 16 16 16 15 15 15 14 14 14 13 13 13 13 12 11 11 11 11 10 10 9 9 9 8 8 8 7 7 6 5 5 5 5 4 3
185 0 0 1 3 7 8 10 11 12 14 14 15 15 16 16 16 17 17 17 17 17 17 17 17 17 17 17 17 17 17 16 16 16 16 16 16 15 15 15 14 14 14 13 13 13 13 12 12 11 11 11 10 10 10 9 9 8 8 8 8 7 7 6 5 5 5 4 4"""


if __name__=='__main__':
    main()
