"""Small CRT models and exact rational tests for the R2 enclosures."""

from fractions import Fraction as F
from itertools import product
import subprocess
from prefix_r2 import prefix, S


def hinge(x, d):
    return max(0, x - d) / (1 - d)


def bridge(a, cols, p, d, f):
    sums = [sum(cols[: j + 1]) for j in range(len(cols))]
    v0 = f(sums[0])
    b = sum((f(v) - f(u)) / p**i for i, (u, v) in enumerate(zip(sums, sums[1:]), 1))
    c = 1 / (1 - d)
    k = 1 / (1 - min(a, d))
    return max(hinge(a, d) + v0 + k * b, c * (a - d) + v0 + c * b)


def check_bridge():
    def f(x):
        return hinge(x, F(1, 3))

    # Compare the new two-stage witness with the true masses of both
    # sieve layers on every set of residues, including genuine covers.
    p, d = 2, F(1, 4)
    cols = [F(1, 3)] * 3
    for a2, a4, a3, a6, a12 in product(
        range(2), range(4), range(3), range(6), range(12)
    ):
        bad = [x % 2 == a2 or x == a4 for x in range(4)]
        a = F(sum(bad), 4)
        g = hinge(a, d)
        w = [(g / a if b else (1 - g) / (1 - a)) / 4 for b in bad]
        future = 0
        for x, mass in enumerate(w):
            hit = sum(
                any(z % mod == res for mod, res in [(3, a3), (6, a6), (12, a12)])
                for z in range(x, 12, 4)
            )
            future += mass * f(F(hit, 3))
        assert g + future <= bridge(a, cols, p, d, f)
    # All coordinate axes, including the switch between the two branches.
    from itertools import combinations_with_replacement

    def score(v):
        return bridge(v[0], v[1:], 3, F(1, 3), f)

    for x in product((F(0), F(1, 4), F(1, 3), F(2, 3)), repeat=4):
        for i, j in combinations_with_replacement(range(4), 2):

            def step(k, second=None):
                y = list(x)
                y[k] += F(1, 6)
                if second is not None:
                    y[second] += F(1, 6)
                return score(y)

            assert step(i, j) + score(x) >= step(i) + step(j)


def check_divisors_and_kernels(binary):
    def divcount(x, j):
        return sum(x % d == 0 for d in range(1, j + 1))

    assert divcount(29, 13277 // 443) == 2 and divcount(31, 13277 // 443) == 1
    for K, p in product((12350, 13278, 13625), (29, 31, 37, 43)):
        for n, r, e in product((1, 6, 36, 72), (29, 31), (0, 1, 2)):
            if r >= p:
                continue
            R = n * r**e
            j = (K - 1) // p
            assert divcount(R, j) == divcount(n, j) + (e > 0) * divcount(n, j // r)
            assert divcount(R, j // p) == divcount(n, j // p)
    numerator, branch = map(
        int, subprocess.check_output([binary, "--r2-fixture"], text=True).split()
    )
    p = 31
    r = 29
    n = 6
    K = 13278
    delta = F(350, 10000)
    cr = F(1, 1 - F(1200, 10000))

    def amount(e):
        C = F(
            divcount(n, (K - 1) // p) + (e > 0) * divcount(n, (K - 1) // p // r), p
        ) + F(divcount(n, (K - 1) // (p * p)), p * p)
        return min(C, max(0, F(4 * (e + 1), p - 1) - delta)) / (1 - delta)

    direct = (1 - cr / r) * amount(0) + sum(
        cr * (r - 1) / r ** (e + 1) * amount(e) for e in range(1, 100)
    )
    assert amount(99) == amount(100)
    direct += cr / r**100 * amount(100)
    assert 0 <= direct - F(numerator, S) < F(1, 10**11)
    vals = [F(0), F(S // 8, S), F(S // 4, S), F(S // 20, S)]
    z = F(1, 16)
    b = F(S // 3, S)
    d = F(27, 100)
    p = 29
    c = 1 / (1 - d)
    kap = 1 / (1 - z)

    def kernel(t):
        return (1 - t / p) * vals[1] + sum(t * (p - 1) / p**i * vals[i] for i in [2, 3])

    exact = min(kernel(kap) + (c - kap) * b, kernel(c) + c * (d - z))
    assert 0 <= exact - F(branch, S) < F(1, 10**12)


def check_new_distributions(binary):
    scalar, response = map(
        int, subprocess.check_output([binary, "--r2-distributions"], text=True).split()
    )
    factors = [(2, F(1)), (997, F(50, 31)), (1009, F(25, 19))]
    from math import prod

    mean = prod(1 + c / (p - 1) for p, c in factors)
    threshold = F(34 * 1012, 10000)
    correction = F(0)
    for es in product(range(3), repeat=3):
        h = prod(1 + e for e in es)
        mass = prod(
            (1 - c / p if e == 0 else c * (p - 1) / p ** (e + 1))
            for (p, c), e in zip(factors, es)
        )
        correction += mass * max(0, threshold - h)
    exact = (mean - threshold + correction) / (1012 * (1 - F(34, 10000)))
    assert 0 <= F(scalar, S) - exact < F(1, 10**10)

    def divs(n):
        return [d for d in range(1, n + 1) if n % d == 0]

    def z(ds, q, k):
        score = F(0)
        for d in ds:
            pe = q
            while d * pe < k:
                pe *= q
            score += F(q, pe * (q - 1))
        return score

    true = F(0)
    for rough in (1, 29):
        ds = divs(30 * rough)
        loads = [
            hinge(
                z([d * 11**v for d in ds for v in range(e + 1)], 37, 13278), F(6, 100)
            )
            for e in range(5)
        ]
        increments = [b - a for a, b in zip(loads, loads[1:])]
        assert increments == sorted(increments)
        true += increments[0] / 20
    assert 0 <= F(response, S) <= true


def check_prefix(binary):
    published = F(
        183094911650617622458764685359451238903,
        1764570451786702440402513892265164800000,
    )
    ps = (2, 3, 5, 7, 11, 13, 17, 19, 23)
    assert prefix(14000, ps) == -((-published.numerator * S) // published.denominator)
    for k, block in [
        (14000, ps),
        (13278, (2, 3, 5, 7, 11, 13, 17, 19, 29)),
        (13625, (2, 3, 5, 7)),
    ]:
        native = int(
            subprocess.check_output(
                [binary, "--prefix-fixture", str(k), *map(str, block)], text=True
            )
        )
        assert prefix(k, block) <= native <= prefix(k, block) + 100000
    # Actual disjoint-support pairs are independent on a CRT product.
    for a, b in product(range(4), range(3)):
        uncovered = F(sum(x % 4 != a and x % 3 != b for x in range(12)), 12)
        assert uncovered == (1 - F(1, 4)) * (1 - F(1, 3))


def check_other_lemmas():
    assert 664579 * 4**13 > 11**13

    # Normalized doubling increments of the worst-exclusion hinge.
    for theta in (F(0), F(1, 3), F(11, 2), F(39)):
        last = 0
        for h in range(1, 80):
            v = F(max(0, 2 * h - theta) - max(0, h - theta), h)
            assert last <= v <= 1
            last = v
    # Feasibility of two-level caps on an actual p^2 CRT digit fibre.
    for p in (2, 3):
        c1, c2 = F(5, 4), F(3, 2)
        for mask in range(1 << (p * p)):
            good = [
                sum(not (mask >> (j + p * k) & 1) for k in range(p)) for j in range(p)
            ]
            avail = [min(c1 / p, c2 * n / (p * p)) for n in good]
            failure = max(0, 1 - sum(avail))
            actual = sum(F(p - n, p) for n in good)
            bound = max(0, 1 - c1 + (c2 / p) * max(0, actual - (1 - c1 / c2)))
            assert failure <= bound
            # Explicitly fill good cells up to their capacity, then fill bad cells.
            rem = F(1)
            m = []
            for x in avail:
                part = min(rem, x)
                m.append(part)
                rem -= part
            assert rem == failure
            for j in range(p):
                extra = min(rem, c1 / p - m[j], c2 * (p - good[j]) / (p * p))
                rem -= extra
            assert rem == 0
    # A conditional stopping threshold is valid on every prefix of each true cover.
    for cover in product(range(2), range(3), range(4), range(6), range(12)):
        mods = (2, 3, 4, 6, 12)
        if not all(any(x % d == a for d, a in zip(mods, cover)) for x in range(12)):
            continue
        for parity in range(2):
            if parity == cover[0]:
                continue
            future = sum(
                F(sum(x % d == a for x in range(parity, 12, 2)), 6)
                for d, a in zip(mods[1:], cover[1:])
            )
            assert hinge(future, F(1, 4)) >= 1
    # Check upper bounds used by the far-block convolution at ordinary primes.
    for ps in ((101, 103), (101, 103, 107), (211, 223, 227, 229)):
        a, b, n = ps[0], ps[-1], len(ps)
        total = F(1)
        for p in ps:
            total *= 1 + F(2, p - 1)
        full = F(a - 1, a - 1 - 2 * n)
        assert total <= full
        w = [F(1)] + [F(0)] * n
        for p in ps:
            z = 1 - F(2, p)
            y = F(4 * (p - 1), p * p)
            w = [z * v + (y * w[i - 1] if i else 0) for i, v in enumerate(w)]
        v = (1 - F(2, b)) ** n
        for j in range(n + 1):
            if j:
                v *= F(4 * (n - j + 1), (a - 2) * j)
            assert w[j] <= v
        assert total - sum(w) <= full * F(n * 2 * (3 * (a - 1) + 1), a * a * (a - 1))
