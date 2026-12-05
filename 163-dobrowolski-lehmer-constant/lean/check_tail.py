"""Check an alternative tail of the prime-prefix calculation in R2, using fractions.

This checks the numerical substitutions. The two prime-index estimates in R2
and its determinant inequality are mathematical inputs to this calculation.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

TARGET = F(66190, 100000)
B = (F(17, 20), F(5, 4))
STEP = F(1, 100)
U = 10**16


@lru_cache(maxsize=16384)
def atanh_log(u):
    v = (u - 1) / (u + 1)
    # Fixed-point bounds for v, v^3, ... on 1 <= u <= 2.
    a = int(v * U)
    b = -floor(-v * U)
    lo, hi = a, b
    low_sum = high_sum = 0
    for j in range(24):
        low_sum += 2 * lo // (2*j + 1)
        high_sum -= (-2 * hi) // (2*j + 1)
        lo = lo * a*a // U**2
        hi = -((-hi * b*b) // U**2)
    assert 2 * U * F(1, 3)**49 / (49 * (1-F(1, 9))) < 1
    return F(low_sum, U), F(high_sum+1, U)


@lru_cache(maxsize=16384)
def logs(u):
    u = F(u)
    if 0 < u < 1:
        low, high = logs(1/u)
        return -high, -low
    assert u >= 1
    k = u.numerator.bit_length() - u.denominator.bit_length()
    if u < 2**k:
        k -= 1
    a, b = atanh_log(u / 2**k)
    lo, hi = atanh_log(F(2))
    return a + k*lo, b + k*hi


def lower(u):
    return logs(u)[0]


def upper(u):
    return logs(u)[1]


def floor(x):
    return x.numerator // x.denominator


def display_coefficient(integer_units):
    whole, fraction = divmod(integer_units, 10**10)
    return f"{whole}.{fraction:010d}"


def first_cell(x):
    return F(floor(lower(x)*1000), 1000)


def cell_bound(x, l, h):
    # t = exp(y)/y >= x/log(x) for actual y >= log(x).
    t0 = x / upper(x)
    eps = 1 / t0**2
    s0 = floor(B[0]*t0**2)
    V, Vh = logs(s0)
    assert V > 5 and s0 >= 100
    # Uniform versions of the two prefix estimates in section 5.
    # log(V)/sqrt(s), 1/V, (V + log(V)/2)/s and 1/s^2 decrease.
    c = 1 + upper(F(1247,1000)) + 2/V + upper(Vh)/isqrt(s0)
    d = F(115,100) - (2*(Vh+upper(Vh)/2)/s0 + F(55001*20,11*s0**2))
    # theta(s) >= s(V+log(V)-c), P(s) <= .55*s^2(V+log(V)-d).
    D, E = [], []
    for b in B:
        assert 2*lower(l)-upper(b) > 2 and b+eps < l*l
        v = 2-(2*upper(l)-lower(b))/l
        assert v>0
        # The decreasing corrections choose the correct interval endpoint.
        assert lower(l)+c-upper(b)-upper(v) > 1
        if lower(l)-upper(2*(b+eps))+d <= 1:
            return F(0)
        D.append(2-(upper(l)+c-lower(b)-lower(v))/l)
        E.append(2 if h is None else 2-(lower(h)-upper(2*(b+eps))+d)/h)
        assert D[-1] > 0 and E[-1] > 0
    g = sum(b*z for b,z in zip(B,D))
    a = g+1/t0
    s = sum(B)+2*eps
    q = a*a+3*B[0]+B[1]+4*eps
    assert 0<g and s+a/t0 < 3 and l>3
    prime = sum(F(55,100)*(b+eps)**2*z for b,z in zip(B,E))
    # 3y bounds log S and a/(t0^3*l) bounds k/(t^4*y).
    return (g*g-q*(1+3/t0)/2)/((s+a/t0)*(prime+a/(t0**3*l)))


def bound(x):
    l = first_cell(x)
    first = cell_bound(x, l, l+STEP)
    if first <= TARGET:
        return first
    worst = first
    while l < 10:
        h = min(l+STEP, 10)
        worst = min(worst, cell_bound(x, l, h))
        l = h
    return min(worst, cell_bound(x, F(10), None))


if __name__ == "__main__":
    for x in range(80, 1001):
        c = bound(x)
        if c > TARGET:
            print("First passing integer x in [80,1000] for this profile and grid:", x)
            print("Uniform tail coefficient, rounded down:", display_coefficient(floor(c*10**10)))
            print("Previous integer's first-cell coefficient, rounded up:",
                  display_coefficient(-floor(-bound(x-1)*10**10)))
            break
    else:
        raise ArithmeticError("No passing endpoint")
