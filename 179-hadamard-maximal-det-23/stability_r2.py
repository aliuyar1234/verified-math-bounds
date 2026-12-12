"""Finite certificates for the two stability theorems. No data downloads."""

from fractions import Fraction as F
from math import isqrt, lcm, prod
from collections import Counter


def balanced(n, s):
    q, r = divmod(n, s)
    return (q,) * (s - r) + (q + 1,) * r


def reduced(n, p):
    ds = [n - 3 + 4 * x for x in p]
    M = prod(ds)
    return M - sum(x * (M // y) for x, y in zip(p, ds))


def block(n, p):
    return reduced(n, p) * (n - 3) ** (sum(p) - len(p))


def differences(xs):
    ans = []
    while xs:
        ans.append(xs[0])
        xs = [b - a for a, b in zip(xs, xs[1:])]
    return ans


def large_orders():
    # An order-s balanced partition, s<=6, is bounded above by equal
    # real parts, with the factor (n-3)^(n-7) removed.
    def equal(n, s):
        x = n - 3 + F(4 * n, s)
        return (n - 3) ** (7 - s) * x ** (s - 1) * (x - n)

    count = 0

    def positive(first, f, degree, weak=False):
        nonlocal count
        coef = differences([f(first + 28 * i) for i in range(degree + 2)])
        assert coef[0] >= 0 and (weak or coef[0] > 0) and min(coef) >= 0 and coef[-1] == 0
        count += 1
        return coef

    def V(n):
        return reduced(n, balanced(n, 7))

    def perturb(n, i, j):
        p = list(balanced(n, 7))
        assert i < j
        p[i] -= 1
        p[j] += 1
        return V(n) - reduced(n, p)

    c = F(2391641, 6488064)
    for n in (63, 67):
        best6 = max(block(n, balanced(n, s)) for s in range(1, 7))
        U = block(n, balanced(n, 7))
        assert best6 == block(n, balanced(n, 6)) < U
        gap = F(n * n * (U - best6), U)
        assert gap == (c if n == 63 else F(55273057, 123306625))
        assert min(F(perturb(n, i, j) * n * n, V(n)) for j in range(1, 7) for i in range(j)) > gap
    assert block(59, balanced(59, 6)) > block(59, balanced(59, 7))
    for start in range(71, 99, 4):
        for s in range(1, 7):
            positive(start, lambda n: (n * n - 1) * V(n) - n * n * equal(n, s), 9)
            base = start + 28 * ((350 - start + 27) // 28)
            positive(base, lambda n: (100 * n - 1) * V(n) - 100 * n * equal(n, s), 8)
        # Replacing two equal smallest parts by x-1,x+1 is best;
        # if only one is small, use two equal largest parts.
        i = int(start % 7 == 6)

        def loss(n):
            return perturb(n, i, i + 1)

        for j in range(1, 7):
            for l in range(j):
                positive(start, lambda n: perturb(n, l, j) - loss(n), 7, True)
        positive(start, lambda n: n * n * loss(n) - F(5625, 10528) * V(n), 9, True)
        positive(start, lambda n: 98 * V(n) - 121 * n * n * loss(n), 9)
        assert differences([loss(start + 28 * t) for t in range(8)])[6:] == [0, 0]
        top = differences([V(start + 28 * t) for t in range(8)])[7]
        leading = differences([(start + 28 * t) ** 2 * loss(start + 28 * t) for t in range(8)])[7]
        assert 121 * leading == 98 * top > 0
    assert c < F(5625, 10528) < F(98, 121) < 1

    # Last merge and last connected clone, n>=63.
    N = 63
    lo = F(11, 7) - F(11, N)
    hi = F(11, 7) + F(1, N)
    h0 = F(4 * N - 18, 11 * N - 25)  # Jensen on a deletion
    h1 = 1 - 1 / hi  # full partition
    assert h0 > F(35, 100)
    assert h1 <= F(37, 100)
    assert (F(1, 7) + F(1, N)) / (F(11, 7) + F(1, N)) <= F(1, 10)
    assert 16 * 8 * (F(1, 2) - F(37, 100) - F(1, 10)) / (hi * F(37, 100)) > 1
    assert 16 * (4 * lo - 1 / h0) * (F(1, 7) - F(3, N)) / (hi * hi) > 1
    f0 = (F(1, 7) - F(2, N)) / lo
    f1 = F(1, 10)
    assert 2 * f0 > f1
    assert 16 * (2 * f0 - f1) * (h0 - F(1, 2) + 3 * f0) > F(1, N)
    assert 3 * (N - 3) * 2 > 4 * N - 6
    assert (1 - F(1, N**2)) * (1 + F(3, N**2)) > 1
    print(
        "RELAXED GAP: finite-difference certificates",
        count,
        "first order 63, minimum n^2 gap",
        c,
        "limit 98/121",
    )


def sparse_constants():
    # N is the first integer covered by the estimates, regardless of residue.
    N = 350
    a = 1 - F(3, N)
    h = 1 - 1 / (a + F(4, 7))
    x, y = F(131, 1000), F(155, 1000)
    H = 1 - 1 / (1 + 4 * y)
    f = x / (1 + 4 * x)
    g = y / (a + 4 * y)
    threshold = 1 - F(1, 100 * N)
    assert 16 * (2 * f + h - F(1, 2)) * threshold / (H * (1 + 4 * y) ** 2) > F(1, 2)
    assert 16 * (x - F(1, N)) * (F(1, 2) - H - g) / (H * (1 + 4 * y)) > F(1, 100)
    variance = F(12, 7 * N) + F(1, 25)
    assert variance < F(45, 1000)
    assert F(6, 7) * variance / N < min(F(1, 7) - x, y - F(1, 7)) ** 2
    assert x - F(1, N) > F(128, 1000) and y + F(1, N) < F(158, 1000)
    # P or P with one deletion, total size n or n-1.
    d = a + 4 * F(128, 1000)
    e = 1 + 4 * F(158, 1000)
    H = 1 - (1 - F(1, N)) / e
    assert h > F(36, 100) and H < F(39, 100)
    L = F(155, 100)
    assert 2 * d * h > 1
    assert 1 / (h * d * d) < L and 4 / (a * d) - 1 / (H * d * d) < L
    assert 1 / a < F(1009, 1000) and 3 * (1 / a + L) < F(77, 10)
    delta = F(15, 1000)
    rho = F(4, 100)
    assert (1 / a + 2 * delta * L) ** 2 * 32 * delta / N < rho * rho
    gain = F(16) * (1 - 2 * delta * L) ** 2 / (1 + rho) - 8 * L
    eta = F(65, 10000)
    assert gain * eta * threshold > F(1, 100)
    # One outward correction, or one reversal of an improving clone.
    assert 3 * (N - 3) * 10 > 7 * (4 * N - 6)
    assert 8 * F(69, 100) * (1 - F(1, 100 * 7)) > F(500, 100)
    assert 8 * F(469, 100) * (1 - F(1, 100 * 7)) > F(700, 100)
    assert eta + F(3, 500) < delta
    assert (F(81, 1000)) ** 2 > eta and F(38, 1000) ** 2 > F(1, 700)
    assert (F(81, 1000) + F(38, 1000)) ** 2 < delta
    qerror = F(1, 100) + 8 * eta * F(77, 10) ** 2 / N
    assert qerror < F(19, 1000)
    beta = 16 * (4 * d - 1 / h) / (e * e)
    assert beta > 19
    assert F(19, 1000) < 19 * F(128, 2000) * F(16, 1000)
    f = F(128, 1000) / (1 + 4 * F(128, 1000))
    g = F(158, 1000) / (a + 4 * F(158, 1000))
    assert 16 * f * (F(1, 2) - H - g) / H > F(4, 100)
    assert 16 * (2 * f - g) * (h - F(1, 2) + 3 * f) / H > F(4, 100)
    assert (1 - F(16, 128)) * F(4, 100) > F(19, 1000)
    # A sharper bound on distance follows just by using r_i-L >= .112n.
    # For the final step use the sharper inverse-vector bound.
    assert g + F(16, 1000) / d < F(1, 4)
    assert max(4 / a, 16 * g / a + 1 / (h * d)) < F(41, 10)
    qerror = F(1, 100) + 8 * eta * F(41, 10) ** 2 / N
    assert qerror < 19 * F(112, 1000) * F(8, 1000)
    assert eta + F(8, 1000) < delta
    # The sparse obstruction uses the smaller eigenvalue, the column
    # norms of G-aI, and the number of touched indices.
    assert 32 * eta / N < (a - 3 * y - F(1, 2)) ** 2 and a - 3 * y > F(1, 2)
    assert 32 * eta / N < (1 - 4 * y) ** 2
    assert 1 + 8 * y + 40 * eta <= F(5, 2)
    assert 2 * eta / N < F(61, 10000) ** 2
    assert F(69, 100) ** 2 < F(1, 2) - 2 * eta
    lower = 3 * (x - 2 * eta) * F(69, 100) - 6 * eta
    assert lower > 0 and lower**2 > 5 * F(61, 10000)
    # Divisibility in two honest partitions.
    assert F(25, 6) * x * x / F(45, 1000) > 1 + 3 * y
    assert min(F(j * j * (7 - j), 7) for j in range(3, 7)) > F(25, 6)
    print("SIGN GAP: sparse perturbation, reverse step, two-Gram and divisibility bounds passed")


def high_partitions(n):
    U = max(block(n, balanced(n, s)) for s in range(1, n + 1))
    cut = U * (100 * n - 1) // (100 * n)
    seen = set()

    def visit(p):
        p = tuple(sorted(p))
        if p in seen or block(n, p) <= cut:
            return
        seen.add(p)
        for i, x in enumerate(p):
            if x < 2:
                continue
            q = list(p)
            q.pop(i)
            for j in range(1, 1 + x // 2):
                visit(q + [j, x - j])
            for j, y in enumerate(q):
                if y >= x:
                    visit(q[:j] + q[j + 1 :] + [x - 1, y + 1])

    for s in range(1, n + 1):
        visit(balanced(n, s))
    return seen, cut


def small_orders():
    # If any nonblock high Gram exists, inspect its last step into a
    # partition. Coordinatewise concavity leaves only boxes' corners
    # and one coordinate next to a corner.
    counts = Counter()
    squares = []
    for n in range(7, 350, 4):
        S, cut = high_partitions(n)
        a = n - 3
        assert (1 - F(1, 100 * n)) * (a + F(1, 2)) > a + F(49, 100)
        assert 8 * F(49, 100) * (1 - F(1, 100 * n)) > F(n, 100)
        hs = set()
        counts["orders"] += 1
        counts["partitions"] += len(S)
        for p in sorted(S):
            D = block(n, p)
            if isqrt(D) ** 2 == D:
                squares.append((n, p))
            for i in range(len(p)):
                r = list(p)
                r[i] -= 1
                hs.add(tuple(sorted(x for x in r if x)))
        counts["deletions"] += len(hs)
        for p in hs:
            A = block(n, p)
            ds = [a + 4 * x for x in p]
            Z = prod(ds)
            z = [Z // d for d in ds]
            H = Z - sum(x * y for x, y in zip(p, z))
            assert H > 0 and all(4 * d * H > a * Z for d in ds)
            # q+1 = [16 (Z sum k - 4 sum k_i^2 z_i) H
            #               + a (Z-4 sum k_i z_i)^2] / (a Z H).
            bound = (((n + 1) * A - cut) * a * Z * H + A - 1) // A
            for mask in range(1 << len(p)):
                u = v = w = 0
                for j, r in enumerate(p):
                    if (mask >> j) & 1:
                        u += r
                        v += r * z[j]
                        w += r * r * z[j]
                if mask.bit_count() >= 2:
                    counts["corners"] += 1
                    assert 16 * (Z * u - 4 * w) * H + a * (Z - 4 * v) ** 2 >= bound
                for j, r in enumerate(p):
                    if r < 2:
                        continue
                    sign = -1 if (mask >> j) & 1 else 1
                    # If r=2 both interval endpoints give the same check.
                    U, V = u + sign, v + sign * z[j]
                    W = w + (1 if sign == 1 else 1 - 2 * r) * z[j]
                    counts["partial"] += 1
                    assert 16 * (Z * U - 4 * W) * H + a * (Z - 4 * V) ** 2 >= bound
    assert squares == [(91, (13,) * 7), (147, (21,) * 7)]
    print("FINITE SIGN GAP:", dict(counts), "square orders", [n for n, p in squares])


def square_criterion():
    # r -> (u,v,w); L=11i+u and C=176i^2+vi+w.
    coeff = {
        1: (5, 155, 33),
        2: (9, 251, 89),
        3: (0, -5, 0),
        4: (4, 91, 12),
        5: (6, 187, 50),
        6: (10, 283, 114),
    }
    pell = {(4, 1): (10, 3), (4, 3): (23, 4), (6, 6): (65, 8)}
    cases = []
    local = 0
    for r, (u, v, w) in coeff.items():
        for i in range(3):  # equality of degree <=2 polynomials
            q = 4 * i + (r + 1) % 4
            A = (11 * q + r - 3) // 4
            B = A + 1
            assert 4 * A == 11 * q + r - 3
            assert 11 * i + u == (A if r % 2 else B)
            assert A * (4 * q + 1) - (7 - r) * q == 176 * i * i + v * i + w
        for i in range(3, 6):
            q = 4 * i + (r + 1) % 4
            n = 7 * q + r
            a = (11 * q + r - 3) // 4
            assert reduced(n, balanced(n, 7)) == 4**6 * a ** (6 - r) * (a + 1) ** (r - 1) * (
                176 * i * i + v * i + w
            )
        if r == 3:
            assert u == w == 0 and v % 11
            continue
        R = 176 * u * u - 11 * v * u + 121 * w
        assert R
        for g in range(1, abs(R) + 1):
            if R % g or any(g % (j * j) == 0 for j in range(2, isqrt(g) + 1)):
                continue
            if (r, g) not in pell:
                for m in (3, 5, 8, 9, 11, 61):
                    sq = {g * t * t % m for t in range(m)}
                    if not any(
                        (11 * i + u) % m in sq and (176 * i * i + v * i + w) % m in sq
                        for i in range(m)
                    ):
                        break
                else:
                    raise AssertionError(("local obstruction missing", r, g))
                local += 1
                continue
            assert v - 32 * u == -37 and 16 * u * u - v * u + 11 * w == 24
            assert 37**2 - 64 * 24 == -167
            d = 11 * g
            U, V = pell[r, g]
            assert U * U - d * V * V == 1
            # All three divisibility tests must be invariant under lifting.
            m = lcm(1056, 32 * g)
            for x in range(isqrt((U * U - 1) * 167) + 1):
                y = isqrt((x * x + 167) // d)
                if d * y * y - x * x != 167:
                    continue
                if g == 6:
                    # Y' = 8X + 65Y keeps Y congruent to 6 modulo 8.
                    assert (U, V) == (65, 8) and y in (6, 14)
                X, Y = x % m, y % m
                period = 0
                while True:
                    assert (X + 37 - 32 * u) % 11 or (X + 37) % (32 * g) or Y % 8
                    X, Y = (U * X + d * V * Y) % m, (V * X + U * Y) % m
                    period += 1
                    if (X, Y) == (x % m, y % m):
                        break
                    assert period <= m * m
                cases.append((r, g, x, y, period))
    assert [case[-1] for case in cases] == [176, 176, 264, 264, 264, 264]
    assert {t for t in range(16) if t * t % 16 == 1} == {1, 7, 9, 15}
    print("SQUARE CRITERION:", local, "modular exclusions, Pell orbits", cases)


def legendre(a, p):
    z = pow(a, (p - 1) // 2, p)
    assert z in (1, p - 1)
    return 1 if z == 1 else -1


def hilbert(a, b, p):
    assert a and b
    i = j = 0
    while a % p == 0:
        i += 1
        a //= p
    while b % p == 0:
        j += 1
        b //= p
    if p == 2:
        t = ((a - 1) // 2) * ((b - 1) // 2) + i * ((b * b - 1) // 8) + j * ((a * a - 1) // 8)
        return -1 if t % 2 else 1
    return (-1) ** (i * j * ((p - 1) // 2)) * legendre(a, p) ** j * legendre(b, p) ** i


def primes_of(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def local_checks():
    from math import gcd

    bad = {}
    for t in (-1, 1, -2, 2):
        q = 16 * t * t + 4 * t + 1
        a, d = 7 * q - 3, 11 * q - 3
        assert 4 * q - 3 == (8 * t + 1) ** 2
        fail = []
        for p in primes_of(14 * q * a * d):
            y = hilbert(-a, d, p)
            assert y == hilbert(a, q, p) * hilbert(d, -7, p)
            if y == -1:
                fail.append(p)
        bad[7 * q] = fail
    assert bad == {91: [2, 5, 7, 11], 147: [3, 19], 399: [11, 13], 511: []}
    assert [t for t in range(11) if (112 * t * t + 28 * t + 4) % 11 == 0] == [9, 10]
    assert [t for t in range(121) if (112 * t * t + 28 * t + 4) % 121 == 0] == [75, 76]
    assert legendre(12 * 7, 11) == -1
    counts = Counter()
    for b in range(231):
        if gcd(b, 231) > 1:
            continue
        x, y, z = legendre(b, 7), legendre(b, 3), legendre(b, 11)
        counts[1 if x == 1 and y == -1 else 2 if x == -1 and y * z == -1 else 0] += 1
    assert counts == {1: 30, 2: 30, 0: 60}
    print("LOCAL FORMS: failed primes", bad, "sieve classes modulo 231", dict(counts))


def check_stability():
    large_orders()
    sparse_constants()
    small_orders()
    square_criterion()
    local_checks()


if __name__ == "__main__":
    check_stability()
