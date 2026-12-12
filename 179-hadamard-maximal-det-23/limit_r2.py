#!/usr/bin/env python3
"""Rational constants, finite case lists and identities for Section 7.11.

The matrix and compactness arguments are in the report. Identities of degree
at most d in any variable can be checked on the grid 0,...,d in that variable.
"""

from fractions import Fraction as F
from itertools import product
import sys

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Run without -O")


def profiles():
    h, d = F(4, 11), F(11, 7)
    balances = [(1 + F(4, s)) ** (s - 1) * F(4, s) for s in range(1, 8)]
    assert balances[-1] > max(4, *balances[:-1])
    assert (F(1, 2) - F(7, 16)) * (4 / d) ** 2 == F(49, 121)
    entry = 4 / d - 1 / (h * d * d)
    assert entry == F(63, 44) > 1 / (h * d * d)
    assert 16 - 8 * entry == F(50, 11)
    assert F(3, 4) - F(1, 3) > F(1, 3)
    assert F(1, 2) - F(8, 3) > -F(9, 4)
    assert min(8 * (3 - F(9, 4)), 8 * (5 - F(8, 3))) == 6

    def cost(s, square_sum):
        return -1 + F(16, 7) * s - F(64, 77) * square_sum + (1 - 4 * F(s, 11)) ** 2 / h

    first = cost(1, 1)
    assert first == F(69, 44)
    for s, e in product(range(3), range(2)):
        assert 77 * (cost(s, e) - first) == 14 + 22 * s + 28 * s**2 - 64 * e
    for delta, t, e in product(range(3), range(3), range(2)):
        excess = 77 * (cost(1 - delta + t, (1 - delta) ** 2 + e) - first)
        assert excess == 50 * delta - 36 * delta**2 + (78 - 56 * delta) * t + 28 * t**2 - 64 * e
        assert 78 - 56 * delta - 36 * (1 - delta) == 42 - 20 * delta
    assert min(50 - 36 * F(1, 2), 42 - 20 * F(1, 2)) == 32
    assert F(11, 18) > F(5, 14) and 39**2 < 4 * 14 * 28
    assert F(14, 77) == F(2, 11)
    print("PROFILES: reference expansion, trace, isolated and assigned costs passed")


def errors():
    level = F(1, 3)
    assert F(49, 121) > level and 2 * F(2, 11) > level
    assert level * F(121, 49) == F(121, 147)
    a = min(F(29, 11), F(50, 11), 6)
    b = min(F(29, 11), F(25, 11), 3)
    m, b2 = level / a, level / b
    assert (m, b2) == (F(11, 87), F(11, 75))
    assert F(2, 7) - b2 > m
    assert max(4 * m, 4 * b2) < F(3, 5) < 1
    assert -1 - (4 - 7) * F(1, 3) == 0 and 3 + F(7, 3) == F(16, 3)
    print("ERRORS: all degree bounds and support contradictions passed")


def distributions():
    lo, hi = F(33166, 10000), F(33167, 10000)
    assert lo**2 < 11 < hi**2
    radius = F(121, 21)
    assert (hi + 2) ** 2 * radius / 49 < F(10, 3) < F(9, 2)
    choices = {}
    for u in range(1, 7):
        a = F(u * (7 - u), 7)
        assert a < 2
        choices[(u % 7, a)] = (u, 7 - u)
    possible = {}
    for u in range(1, 6):
        for v in range(1, 7 - u):
            a = u + v - F((u - v) ** 2, 7)
            if a >= F(10, 3):
                continue
            possible[u, v] = a
            assert ((u - v) % 7, a) not in choices
            choices[(u - v) % 7, a] = (u, 7 - u - v, v)
    assert possible == {(1, 1): 2, (2, 1): F(20, 7), (1, 2): F(20, 7)}
    assert len(choices) == 9
    # The only undetermined coefficient of Q is that of T^3.
    for j in range(8):
        assert (1 + F(j - 7, 4) == 0) == (j == 3)
    # Twice each of two even multiplicities already costs 11 in V/q.
    assert 11 > radius
    print("LEVELS: six two-level and three three-level distributions", possible)


def two_levels():
    # The possible pairs of multiplicities remaining under the variance cap.
    pairs = set()
    for r in (1, 3, 5):
        for u in range(1, 7 - r):
            v = 7 - r - u
            z = F(121, 3) - 2 * u * v * r
            if z >= 0 and z**2 >= 4 * u * v * (r + u) * (r + v) * r**2:
                pairs.add((r, u, v))
    assert pairs == {(1, 1, 5), (1, 5, 1), (1, 2, 4), (1, 4, 2)}
    for A, B in product(range(3), repeat=2):
        c2 = 4 * A * B - 3 + 4 * A - 4 * B
        c = B - 3 * A + 1
        e = B - A
        # The singleton equation and the factorization after substitution.
        assert c2 + 8 * c + 16 + 4 * (-(B + 1) + 5 * (A - 1)) == 4 * A * B - 3
        assert c * c - c2 == e * (e - 8 * A + 6) - 4 * A + 4
    for t in range(3):
        assert (t - 3) ** 2 - 4 * t == (t - 1) * (t - 9)
        assert (7 - t) ** 2 - 16 * t == (t - 15) ** 2 - 16 * 11
    assert F(6, 9) + 10 * 9 + 10 > F(121, 3)
    for r, k, delta in product((2, 4, 6), range(3), range(3)):
        s = 7 - r
        x, y = k * delta, (k - 1) * delta
        N = r * x + s * y
        sq = 4 * x - 4 * s * (k - 1) - 3
        twice = 7 * k - s - 4 - delta
        assert 4 * y + 4 * r * k - 3 == sq + 4 * twice + 16
        assert sq + twice * (delta + 4) + (delta + 4) ** 2 == N - 3 + 4 * x + 4 * r * k
    print("TWO LEVELS: variance, divisibility and quadratic identities passed")


def three_levels():
    for x, p, k in product(range(2), repeat=3):
        # p=A+B, k=x/A+x/B. Substitute 7b^2 = 4n+3, n=7x-p.
        assert 7 * (4 * x - 3) - (4 * (7 * x - p) + 3 + 28 * (k - 2)) == 4 * (8 + p - 7 * k)
    assert 7 * 2 > 8 and 10 * 7 > F(121, 3)
    lo, hi = F(33166, 10000), F(33167, 10000)
    d = lo - 2
    radius = F(121, 21)
    assert hi * (radius - d**2 * F(20, 7)) < (d + F(1, 3)) ** 2
    assert d > F(1, 3) and radius < (3 - F(4, 7)) ** 2
    print("THREE LEVELS: middle-size equation and exact ordering margin passed")


def check_limit():
    profiles()
    errors()
    distributions()
    two_levels()
    three_levels()
    print("ASYMPTOTIC 1/(3n) CONSTANT CHECKS PASS")


if __name__ == "__main__":
    check_limit()
