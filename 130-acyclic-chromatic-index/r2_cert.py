#!/usr/bin/env python3
"""Exact scalar checks for R2. The ideal switching threshold is conditional."""
from fractions import Fraction as F


def poly_product(left, right):
    out = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            out[i + j] += x * y
    return out


def ideal(b):
    return 2 + b + 1 / (b * b * (b + 2))


def derivative_numerator(b):
    return b**3 * (b + 2)**2 - 3*b - 4


def weak_switching_model():
    b = F(131080823, 10**8)
    for c, feasible in [(F(364824317,10**8), False), (F(364824318,10**8), True)]:
        a = 1 - 1/c
        den = b*(b*b-a*a)
        value = 2+b+a*a/den
        slope = 1-a*a*(3*b*b-a*a)/den**2
        if feasible:
            assert a < b < c-2 and value < c
        else:
            # Convexity: the tangent at b bounds the function below throughout this interval.
            lo, hi = a, c-2
            # Enclose the interior minimum tightly enough using derivative signs.
            left, right = b-F(1,10**6), b+F(1,10**6)
            def dnum(t):
                return (t*(t*t-a*a))**2-a*a*(3*t*t-a*a)
            assert lo < left < right < hi and dnum(left) < 0 < dnum(right)
            assert min(value+slope*(x-b) for x in (left,right)) > c
    print('Stage-A model with iterated marginal factor (conditional): threshold between 3.64824317 and 3.64824318.')


def main():
    # (baseline(b)-4) b(b^2-1) = (b^2-b-1)^2, coefficients in increasing order.
    assert poly_product([-1, -1, 1], [-1, -1, 1]) == [1, 2, -1, -2, 1]
    lo, hi = F(0), F(2)
    for _ in range(90):
        mid = (lo + hi) / 2
        if derivative_numerator(mid) < 0:
            lo = mid
        else:
            hi = mid
    assert 0 < lo < hi and derivative_numerator(lo) < 0 < derivative_numerator(hi)
    # Increasing linear term and decreasing reciprocal term, both enclosed separately.
    lower = 2 + lo + 1 / (hi**2 * (hi + 2))
    upper = ideal(hi)
    scale = 10**8
    bottom = lower * scale // 1
    assert upper * scale < bottom + 1
    print(f'Ideal (unproved) coefficient strictly between {bottom}/{scale} and {bottom+1}/{scale}.')
    print(f'Ideal minimizer lies between {lo*scale//1}/{scale} and {hi*scale//1+1}/{scale}.')
    b = F(4, 3)
    restricted = 2 + b + F(1, 5) / (b * (b*b - 1))
    assert restricted == F(1481, 420) < F(3569, 1000)
    print('Proved for maximum codegree at most (Delta-1)/5:', restricted)
    b = F(27, 25)
    sparse = 2 + b + F(1, 100) / (b * (b*b - 1))
    assert sparse == F(880489, 280800) < F(3142, 1000)
    print('Proved for maximum codegree at most (Delta-1)/100:', sparse)
    weak_switching_model()
    print('Unrestricted baseline: 4. A fixed number of extra colors leaves this coefficient unchanged.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    main()
