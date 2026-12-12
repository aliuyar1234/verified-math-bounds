"""Exact constants in §§7.12 and 8.7. No graph search or numerical solver."""

import sys

sys.dont_write_bytecode = True
# ruff: noqa: E402
from fractions import Fraction as F
from math import isqrt
from stability_r2 import balanced, reduced, differences


def above_six():
    """Forward differences for (20n-1)V-20n M_s on all seven tails."""
    for start in range(263, 291, 4):
        for s in range(1, 7):
            values = []
            for n in range(start, start + 280, 28):
                a = n - 3
                d = a + F(4 * n, s)
                v = reduced(n, balanced(n, 7))
                values.append((20 * n - 1) * v - 20 * n * a ** (7 - s) * d ** (s - 1) * (d - n))
            coeffs = differences(values)
            assert len(coeffs) == 10 and coeffs[0] > 0 and min(coeffs) >= 0 and coeffs[-1] == 0


def upper_root(x):
    v = F(isqrt(x.numerator * 10**12 // x.denominator) + 1, 10**6)
    assert v * v > x and (v - F(1, 10**6)) ** 2 <= x
    return v


def explicit_constants():
    N = 260
    loss = F(1, 20)
    rho = 1 - loss / N
    A = 1 - F(3, N)
    D = A + F(4, 7)
    alpha, beta = F(118, 1000), F(168, 1000)
    lo, hi = F(114, 1000), F(172, 1000)
    variance = F(18, 100)
    dev = F(1, 40)
    assert F(6, 7) * variance / N < min(F(1, 7) - alpha, beta - F(1, 7)) ** 2
    assert F(6, 7) * variance / N < dev**2
    assert lo + F(1, N) < alpha and beta + F(1, N) < hi
    assert variance + 4 * dev + F(2, N) < F(29, 100)
    d = A + 4 * lo
    upper = 1 + 4 * hi
    h = F(358, 1000)
    H = F(4, 11)
    assert 1 - 1 / D > h
    assert (1 + 4 * F(29, 100) / d) / D**2 < 3 * F(49, 121)
    assert (
        16 * rho * (alpha - F(1, N)) * (F(1, 2) - H - beta / (A + 4 * beta)) / ((1 + 4 * beta) * H)
        > loss
    )
    # Loss from real balance. The coefficient below is concave in the
    # signed deviation, so checking the two endpoints suffices.
    c = F(442, 1000)
    z = F(75, 1000)
    assert A / (4 * (D - 1)) < c and 4 * (dev + F(1, N)) / D < z
    for v in (-z, z):
        assert (F(1, 2) - v / 3 - c / (1 + v)) * 16 / F(11, 7) ** 2 > F(305, 1000)
    z0 = F(1, 100)
    eps = F(1, 10000)
    assert 4 / (N * D) < z0
    coeff = 16 * F(12, 7) / D**2
    assert c * coeff / ((1 - z0) * N * N) < eps
    assert coeff * (1 / (2 * (1 - z0)) - F(7, 16) / ((1 + z0) * (1 + eps))) < 1
    assert loss / rho + F(1, N) < F(305, 1000) * variance
    K = F(3, 2)
    assert 2 * h * d > 1
    assert 4 / (A * d) - 1 / (H * d**2) < K and 1 / (h * d**2) < K
    assert 16 * (4 / upper - 1 / (h * upper**2)) > 22

    # s=m/n, with diagonal and cross terms bounded as in §7.10.
    def gamma(s):
        norm = (1 / A + 2 * s * K) * upper_root(32 * s / N)
        l2 = 16 - 16 * K * (s + F(1, N)) / A - 32 * K * K * s / N
        assert norm < 1 and l2 > 0
        return l2 * (1 - 2 * norm / 3) - 8 * K

    mids = [F(i, 1000) for i in [20, 25, 35, 50, 60]]
    assert gamma(mids[-1]) > 0
    for left, right in zip(mids, mids[1:]):
        assert rho * left * gamma(right) > loss
    # Reverse steps.
    eta = mids[0]
    assert 3 * A / (A + 3) - loss > 0
    assert (upper_root(eta) + upper_root(F(1, N))) ** 2 < mids[-1]
    assert 3 / A + 3 * K < F(76, 10)
    assert loss + 8 * F(76, 10) ** 2 * eta / N < F(86, 1000)
    f = lo / (1 + 4 * lo)
    g = hi / (A + 4 * hi)
    gap = F(1, 10)
    assert 16 * f * (F(1, 2) - H - g) / H > gap
    assert 16 * (2 * f - g) * (h - F(1, 2) + 3 * f) / H > gap
    assert 11 * lo**2 > gap
    assert 11 * lo * F(69, 1000) > F(86, 1000)
    assert g + F(69, 1000) / d < F(1, 4)
    assert max(4 / A, 16 * g / A + 1 / (h * d)) < F(41, 10)
    assert loss + 8 * F(41, 10) ** 2 * eta / N < F(61, 1000)
    assert 11 * lo * F(49, 1000) > F(61, 1000)
    assert F(49, 1000) < lo / 2 and 22 * F(4, 100) * (lo - F(4, 100)) > F(61, 1000)
    # Coupling the two sign Grams.
    err = F(1, 20)
    assert 32 * eta / N < err**2
    assert 1 + 4 * beta + err < F(173, 100)
    assert 1 + 8 * beta + 40 * eta < F(315, 100)
    assert A - F(1, 100) - err > F(928, 1000)
    assert F(928, 1000) - 2 * eta > F(94, 100) ** 2
    for k0, kn, s0 in ((1, F(1, N), F(34, 100)), (2, F(1, 100), F(17, 100))):
        assert 2 * eta / (k0 * alpha) < s0
        t = 3 * alpha * ((1 / upper_root(1 / (1 - s0))) * F(94, 100) - upper_root(2 * eta * s0))
        assert t - err * upper_root(2 * eta) > upper_root(F(173, 100) * F(315, 100) * kn)
    # Weighted variance of row sums.
    assert 4 * variance < 3
    assert F(1208, 1000) ** 2 < A + 4 * alpha and F(757, 1000) ** 2 > F(4, 7)
    assert F(1208 - 757, 1000) > F(45, 100)
    assert beta * variance / F(45, 100) ** 2 < F(15, 100) < 2 * alpha * (1 - 2 * alpha)
    assert 24 * alpha > 7 * variance and 2 * beta < 1
    assert 13 * 20 > 259 and F(363, 28) * 20 > 15
    print("EXPLICIT GAP: 42 polynomial tails and all rational bounds passed", flush=True)


def sizes():
    # r even, s odd. In fact none of the 24 possibilities gives
    # integral k and Delta, even before testing the part sizes.
    for r in (2, 4, 6):
        s = 7 - r
        assert abs(4 - s) <= 3 and 4 * r / F(11, 4) < 9
        for z in range(1, 9):

            def numerator(k):
                return (4 * r - 7 * z) * k + (z + s - 4) * z

            def f(k):
                e = numerator(k)
                return (
                    ((7 * k - s - 4) * z - e) ** 2
                    - 16 * k * (e - s * z) * z
                    - (16 * s - 12) * z * z
                )

            c = f(0)
            b = (f(1) - f(-1)) // 2
            a = f(1) - b - c
            assert a != 0 and f(-1) == a - b + c and f(2) == 4 * a + 2 * b + c
            disc = b * b - 4 * a * c
            if disc >= 0 and isqrt(disc) ** 2 == disc:
                for t in (isqrt(disc), -isqrt(disc)):
                    k, rem = divmod(t - b, 2 * a)
                    assert rem or numerator(k) % z
    print("UNEQUAL LEVEL SIZES: all 24 quadratic tests passed", flush=True)


def pell():
    assert 73**2 - 37 * 12**2 == 1 and 34**2 - 37 == 1119
    assert 11 * 25**2 - 7 * 31**2 == 4 * 37 and 21 * 25**2 - 9 * 31**2 == 4 * 1119
    for sign in (-1, 1):
        y, b = 34, 1
        for j in range(1, 151):
            y, b = 73 * y + sign * 444 * b, sign * 12 * y + 73 * b
            assert y % 2 == 0 and b % 8 == 1 and y * y - 37 * b * b == 1119
            assert (11 * b * b + 21) * 625 == 4 * y * y + (7 * b * b + 9) * 31**2
            if j == 1:
                assert 7 * (b * b + 3) // 4 == {-1: 196399, 1: 404887}[sign]
    assert 3 not in {i**2 % 7 for i in range(7)}
    print("PELL: identities and 300 signed steps checked", flush=True)


def check():
    above_six()
    explicit_constants()
    sizes()
    pell()
    print("UNIFORM 1/(20n) AND ARITHMETIC CHECKS PASS", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check()
