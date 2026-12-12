"""Integer sizes, array capacities and supporting checks for the exact engines."""

from fractions import Fraction as F
from math import prod

from exceptional_r2 import partitions
from stability_r2 import balanced, block

S64 = 1 << 63
S128 = 1 << 127


def hull(n, h, r):
    points = {}
    for p in partitions(r):
        m = prod((h - 1) ** (t - 1) * (h - 1 + t) for t in p)
        w = sum(t * (m // (h - 1 + t)) for t in p)
        D = 4 * m - w
        assert 0 < D <= 4 * m < S64 and m <= h**r
        if r:
            assert D * 4 ** (r - 1) == block(n, p)
        points[m] = max(points.get(m, 0), D)
    vertices = []
    for m, y in sorted(points.items()):
        while len(vertices) > 1:
            (a, b), (x, c) = vertices[-2:]
            if F(c - b, x - a) > F(y - c, m - x):
                break
            vertices.pop()
        vertices.append((m, y))
    return len(vertices)


def square_classes():
    """Check all classes, both bit encodings, both pivot formulas."""
    from math import isqrt
    from stability_r2 import hilbert

    primes = [p for p in range(2, 132) if all(p % q for q in range(2, isqrt(p) + 1))]
    assert len(primes) == 32
    trials = 0
    for p in primes:
        nonres = 0 if p == 2 else next(a for a in range(1, p) if pow(a, (p - 1) // 2, p) != 1)
        units = [1, 3, 5, 7] if p == 2 else [1, nonres]
        values = [t * p**j for t in units for j in (0, 1)]

        def codes(x):
            j = 0
            while x % p == 0:
                x //= p
                j ^= 1
            if p == 2:
                return (x % 8) | (j << 3), (x & 6) | j
            bit = int(pow(x, (p - 1) // 2, p) != 1)
            return bit | (j << 1), j | (bit << 1)

        def left(a, b):
            if p == 2:
                return (
                    ((a >> 1) & (b >> 1))
                    ^ ((a >> 3) & ((b * b - 1) >> 3))
                    ^ ((b >> 3) & ((a * a - 1) >> 3))
                ) & 1
            return ((a & (b >> 1)) ^ (b & (a >> 1)) ^ ((a >> 1) & (b >> 1) & (p >> 1))) & 1

        def right(x, y):
            a, b, s, t = x & 1, y & 1, x >> 1, y >> 1
            if p == 2:
                return (s * t + a * t * (t + 1) // 2 + b * s * (s + 1) // 2) & 1
            return (a * b * ((p - 1) // 2) + s * b + t * a) & 1

        assert len({codes(x)[0] for x in values}) == len(values)
        assert len({codes(x)[1] for x in values}) == len(values)
        for d in values:
            a, x = codes(d)
            neg = ((a & 8) | ((-a) & 7)) if p == 2 else a ^ ((p >> 1) & 1)
            assert neg == codes(-d)[0]
            for e in values:
                b, y = codes(e)
                assert codes(d * e)[1] == (x ^ y)
                assert (-1) ** left(a, b) == (-1) ** right(x, y) == hilbert(d, e, p)
                # Full last two pivots have classes e/d and 1/e.
                A = left(neg, b) ^ left(a, codes(-1)[0])
                B = right(x, y ^ x) ^ right(y, y)
                assert (-1) ** A == (-1) ** B == hilbert(d, -e, p) * hilbert(e, -1, p)
                trials += 1
    assert trials == 560
    print("LOCAL CLASSES", trials, "pairs, both pivot formulas agree")


def check_bounds():
    square_classes()
    # Upward/downward quotient sizing in the component score.
    unit = 2**30
    lo = unit * 62 // 64
    hi = unit * 67 // 64
    for _ in range(6):
        assert hi * hi < 2**128
        lo = lo * lo // unit
        hi = hi * hi // unit
    assert 0 < lo <= hi < 64 * unit
    assert (2**64 - 1) ** 2 + unit - 1 < 2**128
    assert (1 << 23) < (1 << 32)
    for n in (15, 19, 23):
        h = (n + 1) // 4
        m = h**n
        assert 4 * m < S64 and 32 * m * m < S128
        # The number of surviving pad options can never exceed this.
        lengths = [hull(n, h, r) for r in range(n + 1)]
        assert lengths == [1] + list(range(1, n + 1)) and max(lengths) < 24
        assert (unit**2 + 64 * unit) * m < 2**128
        assert 64 * (101 * n * m + 3 * 101 * n * m) * unit < 2**128
        # A partial sum of one adjugate row of B uses at most n entries.
        assert n * h ** (n - 1) < S64 and 2 * n * h ** (n - 2) < S64
        assert 4 * (n - 1) * h ** (n - 2) < S64
        assert 4 * (n - 1) ** 2 * h ** (n - 3) < S64
        assert 111 * h ** (n - 2) < S64 and 12 * h ** (n - 1) < S64
        assert 2 * h * (h + 2) + 2 * 7 + 1 <= 111 and h * (h + 2) < 7**2
        # The failed trial in the reverse step still uses at most
        # n-1 previous coordinates. Projection terms have one scale each.
        assert 100 * h ** (2 * n - 2) + 4 * m * m < S128
        assert 120 * h ** (2 * n - 2) < S128
        assert 6 * 4 * h ** (2 * n - 2) + 9 * h ** (2 * n - 2) < S128
        assert n * n * 2**30 < S64 and 6 * 2**44 * m < S128
        V = [4]
        for j in range(1, n + 1):
            U = max(block(n, balanced(j, s)) for s in range(1, j + 1))
            x, r = divmod(U, 4 ** (j - 1))
            assert r == 0 and 0 < x < S64
            V.append(x)
        assert V[n] <= m and V[n] < 2**60
        # The determinant at any tested full root, and the 20 -> 22
        # shared step. Even an indefinite final two-row extension has
        # |z| <= (n+7)d/4 when both one-row extensions are positive.
        for j in range(1, n - 1):
            assert (4 * j + 4) * V[j] < S64
            assert F((n + 7) ** 2, 16) * V[j] < S64
            assert ((n + 7) ** 2 + 16 * n) * V[j] ** 2 < S128
        # The product T*d and the profile square residue arithmetic.
        assert V[n] * V[n - 1] < S128 and 800000000**2 < S64
        for period in (64 * 9 * 5 * 7, 11 * 13 * 17 * 19, 23 * 29 * 31):
            assert (period - 1) ** 2 < S64
        # The x_i in the score is strictly between -2 and 3.
        assert F(187, 101) < 2 and 4 * F(72, 101) < 3
        assert (unit * unit + lo - 1) // lo < (1 << 56)
        # Common denominator cancellations in make_plan.
        assert 64 * h ** (2 * n - 2) < S128

        # Kij is bounded by the maximum normalized (j-1)-minor.
        for j in range(1, n - 1):
            cost = F(n * V[j], 4) + F(49 * j * j * V[j - 1], 16)
            assert cost + (7 * j + 4) * V[j - 1] < S64
            assert 4 * j * V[j - 1] < S64 and (j + 1) * V[j] < S64
            assert (4 * j + 4) * V[j] < S64
        assert 80 * V[n - 2] < S64
        assert V[n] * V[n - 2] < (1 << 58) ** 2
        assert V[n] + 2 * V[n - 1] + V[n - 2] < S64
        # For the independent raw column checker, the product of two
        # signed words and a subtraction fit in a signed double word.
        assert S64**2 + S64 * (S64 - 1) < S128
        assert n * V[n - 1] < S64 and 4 * n * n * V[n - 1] < S128
        print("INTEGER RANGES", n, "pad capacity", max(lengths), "normalized last three", V[-3:])
    assert 2**64 > 2 * 711034614**2
    for p in [5, 31, 1009]:
        assert all(p % q for q in range(2, p))


if __name__ == "__main__":
    check_bounds()
