#!/usr/bin/env python3
"""Exact certificates for Track 161. Python 3 standard library only."""
from fractions import Fraction as F
from math import factorial, isqrt

Q = F(1025, 256)
SIGMA = F(1, 1024)
P = 2**32
GRID = 2**52


def root_upper(x, degree=2):
    """Outward dyadic square/fourth root for a nonnegative rational."""
    v = x.numerator * GRID**degree // x.denominator
    k = isqrt(v)
    if degree == 4:
        k = isqrt(k)
    return F(k + 1, GRID)


def primes_up_to(n):
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = b'\x00' * ((n-p*p)//p + 1)
    return [p for p in range(2, n+1) if sieve[p]]


def norm_upper(p):
    """Upper bound on the convolution form with lambda = p**(-1/Q)."""
    j = (p-1).bit_length()
    u = 1 + F(j, 1400)
    l = root_upper(u/p, 4)
    l2 = l*l
    young = root_upper((1+l2)/(1-l2))
    peak = ((1-l)/(1+l))**2
    g4 = 2*l**4/(1-l**4)
    g2 = root_upper(g4)
    g = root_upper(g4, 4)
    if g <= F(1, 2):
        excess = g4/(2*(1-2*g2))
    else:
        excess = (1+g)*root_upper(F(1, 2))-1
    denominator = 1-(1-peak)*root_upper(1-peak)
    return min(young, 1+excess/denominator)


def prime_count(n):
    """Eratosthenes on the distinct quotients floor(n/j)."""
    values = []
    i = 1
    while i <= n:
        v = n//i
        values.append(v)
        i = n//v + 1
    count = {v: v-1 for v in values}
    for p in range(2, isqrt(n)+1):
        before = count[p-1]
        if count[p] == before:
            continue
        for v in values:
            if v < p*p:
                break
            count[v] -= count[v//p] - before
    return count[n]


def ceil_f(x):
    return -(-x.numerator // x.denominator)


def certificate():
    for j in range(1, 33):
        assert (1+F(j, 1400))**1025 > 2**j
    assert Q == 4*(1+SIGMA)
    # Concentration in the large prime coordinates.
    assert 250**Q.numerator < 2**(32*Q.denominator)
    assert F(247,249)**4 > F(29,30)
    slope = 2*root_upper(2/(1-F(1,250)**4),4)
    assert slope/(1-F(251,249)*root_upper(F(1,30))) < 3
    assert F(251,249)*3**6 < 737
    assert 6/Q-1 > F(255,512)
    assert (737*40*F(512,255))**16 < 2**255
    # For p > 2**13, lambda < 1/8, M(lambda) <= 1 + 3 lambda**4/2.
    assert 13/Q > 3
    l = F(1, 8)
    peak = ((1-l)/(1+l))**2
    g4 = 2*l**4/(1-l**4)
    assert root_upper(g4, 4) < F(1, 2)
    factor = 1/((1-l**4)*(1-2*root_upper(g4))*(1-(1-peak)*root_upper(1-peak)))
    assert factor < F(3, 2)
    # Product for archimedean coordinate (p=2) and primes up to 8192.
    product = GRID
    for p in [2, *primes_up_to(2**13)]:
        product = ceil_f(product*norm_upper(p))
    small_product = F(product, GRID)
    # Tail interval upper bounds for the sum of reciprocals. Exact prime counts.
    tail = F(0)
    left = 2**13
    last_count = prime_count(left)
    rows = []
    for j in range(13, 32):
        for quarter in range(1, 5):
            right = 2**j + quarter*2**(j-2)
            current = prime_count(right)
            u = 1+F(j+1, 1400)
            l = root_upper(u/left, 4)
            peak = ((1-l)/(1+l))**2
            g4 = 2*l**4/(1-l**4)
            factor = 1/((1-l**4)*(1-2*root_upper(g4))*(1-(1-peak)*root_upper(1-peak)))
            # Round the coefficient outward before accumulation.
            coefficient = F(ceil_f(factor*u*GRID), GRID)
            tail += coefficient*F(current-last_count, left)
            left, last_count = right, current
        if j in (15, 19, 23, 27, 31):
            rows.append((j+1, current, ceil_f(tail*1000)))
    log_tail = tail
    print('Small-prime norm product <', ceil_f(small_product))
    print('Tail certificates (log2 endpoint, prime count, upper log cost in thousandths):', rows)
    # exp(u) <= (1-u/1024)**(-1024), from exp(-v) >= 1-v.
    assert 0 < log_tail < 1024
    # Bound exp(log_tail) by repeated squaring, rounded upwards.
    value = ceil_f(GRID/(1-log_tail/1024))
    for _ in range(10):
        value = (value*value + GRID-1)//GRID
    total_norm = small_product*F(value, GRID)
    budget_bits = 0
    while total_norm**Q.numerator > 2**(budget_bits*Q.denominator):
        budget_bits += 1
    assert total_norm < 5900
    assert small_product < 2000 and tail < F(1079,1000)
    assert 2000*(1-F(1079,1000*1024))**(-1024) < 5900
    assert rows[-1][1] == 203280221 and prime_count(2**30) == 54400028
    assert budget_bits <= 51
    print('Local norm product < 5900; its q-th power <= 2**%d' % budget_bits)
    print('Exact prime count at 2**32:', last_count)
    check_theorem()
    return budget_bits


def check_theorem():
    n_budget = 80000
    exponent = 43_600_000_000
    density_scale = 21_000_000_000
    small_part = 2**39
    survived = F(39,40)-F(1,1024)
    # Circle and direct target-radius certificates, including the root interval.
    y = F(99,70)
    def gap(x):
        return 1-x/y-x*y/2+(x*x-x/32)*F(31,64)
    assert gap(F(1)) == F(390473,7096320)
    assert gap(F(57,50)) == F(20359,591360000) > 0
    for x, positive in [(F(114010,100000),True),(F(114011,100000),False)]:
        a = 1+F(31,64)*x*x-F(31,2048)*x
        assert (a*a > 2*x*x) == positive
    assert 1-F(5,7)-F(1,5)==F(3,35)
    assert F(3,35)-F(171,2000)==F(3,14000)
    d=F(171,1000)-F(1,1024)
    assert ((d*(Q-2)+F(1,64))/Q)**1025 > F(1,2**14)**256
    assert 5900**1025 < 2**(51*256)
    assert n_budget-73*1025 > 11
    assert 2*n_budget+4 < exponent+11
    assert 2**(17*256)*(5900/survived)**1025*F(7,3)**256 < density_scale**512
    assert F(4,3)**4 < F(7,6)*sum(F(1,factorial(i)) for i in range(7))
    # Prime estimates. exp(30*0.922) is bounded below by a finite Taylor sum.
    A = F(922,1000)*30
    assert sum(A**k/factorial(k) for k in range(85)) > F(2**15*3**10*5**6,30)
    b = lambda t:t-t//2-t//3-t//5+t//30
    assert set(map(b,range(30)))=={0,1} and all(b(t)==1 for t in range(1,6))
    assert 1-F(1,2)-F(1,3)-F(1,5)+F(1,30)==0
    assert F(6,5)*F(922,1000)+F(20*33**2,P)<F(1107,1000)
    assert F(1000,999)*F(1107,1000)+F(2_000_000,2**1000)<F(10,9)
    assert 2*(F(1,3)+F(1,81))>F(69,100)
    assert (203280221-54400028)*30*F(69,100)>F(7,10)*P
    assert 1+F(1,5)+F(1,50)>F(39,32)
    assert F(1107,1000)*F(1,5)+F(407,1000)/(32*F(69,100))<F(6,25)
    assert F(exponent-39,exponent-71)+F(exponent-39,2**64)<F(10,9)
    assert density_scale*(F(1,small_part)+F(10,9)*F(31,25)/(F(69,100)*(exponent-39))) < 1
    assert density_scale**2 < 2**80 and 80 < exponent and exponent-39>1_000_000
    assert 2**43-4 > exponent+11
    print('PASS: geometry, layer-cake, concentration, sieve, rank contradiction and final exponent')


if __name__ == '__main__':
    certificate()
