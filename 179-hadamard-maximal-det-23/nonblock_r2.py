"""Exact second-best non-block theorem and limiting deficit spectrum.

'Non-block' here allows every relaxed Gram outside all clique partitions,
including ones with entries other than the two central values.
"""

from collections import Counter
from fractions import Fraction as F
from math import prod

from stability_r2 import balanced, block, differences, reduced


def deleted(n, x, rest):
    # Remove one edge inside a part of size x.
    assert x >= 3 and x + sum(rest) == n
    a = n - 3
    p = (x,) + rest
    d = a + 4 * x
    h = 1 - sum(F(t, a + 4 * t) for t in p)
    c = -F(4, a * d) + F(1, d * d) / h
    D = block(n, p) * (1 - F(16, a * a) - 8 * (1 + F(4, a)) * c)
    assert D.denominator == 1 and D > 0
    return int(D)


def large():
    # Numerator and denominator of the scaled loss for the balanced
    # seven parts. Both are polynomials of degree at most eleven.
    def ratio(n):
        p = balanced(n, 7)
        a = n - 3
        d = a + 4 * p[0]
        Z = prod(a + 4 * x for x in p)
        H = reduced(n, p)
        return n * n * (
            16 * d * d * H - 32 * (a + 4) * d * H + 8 * a * (a + 4) * Z
        ), a * a * d * d * H

    for start in range(71, 99, 4):
        P, Q = zip(*(ratio(start + 28 * t) for t in range(13)))
        low = differences([11 * x - 50 * y for x, y in zip(P, Q)])
        high = differences([5 * y - x for x, y in zip(P, Q)])
        assert min(low[:11]) > 0 and low[11:] == [0, 0]
        assert min(high[:12]) > 0 and high[12] == 0
        assert differences(Q)[11] > 0
        first = start + 28 * ((500 - start + 27) // 28)
        P, Q = zip(*(ratio(first + 28 * t) for t in range(13)))
        high = differences([23 * y - 5 * x for x, y in zip(P, Q)])
        assert min(high[:12]) > 0 and high[12] == 0

    # Uniform constants for orders at least 500.
    N = 500
    A = 1 - F(3, N)
    L = F(155, 100)
    threshold = 1 - F(5, N * N)
    gamma = 16 * (1 - 2 * F(15, 1000) * L) ** 2 / F(104, 100) - 8 * L
    assert 4 * gamma * threshold > 5
    assert 1 - 6 * L / N > F(981, 1000)
    assert (1 / A + 6 * L / N) ** 2 * 96 / N**2 < F(21, 1000) ** 2
    gamma2 = 16 * F(981, 1000) ** 2 / F(1021, 1000) - 8 * L
    assert 2 * gamma2 * threshold > 5
    assert F(12, 7) + 4 * 5 < 22
    assert F(6, 7) * (F(12, 7) + 4 * 5) < 25
    d = F(11, 7) - F(23, N)
    assert 4 * 22 / d < 3 * N * A / (A + F(3, N))
    assert 1 - 1 / (A + F(4, 7)) > F(36, 100)
    assert 2 * F(36, 100) * d > 1
    assert 1 / (F(36, 100) * d * d) < F(6, 5)
    assert 4 / (A * d) - 1 / (F(4, 11) * d * d) < F(146, 100)
    assert 16 * (1 - 2 * L / N) - 8 * F(6, 5) > 6
    assert 16 - 8 * (1 + F(4, N - 3)) * F(146, 100) > F(21, 5)
    assert F(5625, 10528) + threshold * F(21, 5) > F(23, 5)
    print("NON-BLOCK: large-order constants and 21 polynomial comparisons passed")


def partitions_above(n, cut, *, cap=None):
    # For any partition, there is a path to a balanced partition with
    # nondecreasing determinant. Reverse every allowed move, including ties.
    seen = set()

    def visit(p):
        p = tuple(sorted(p))
        if p in seen or block(n, p) <= cut:
            return
        seen.add(p)
        for x in set(p):
            if x < 2:
                continue
            q = list(p)
            q.remove(x)
            for t in range(1, x // 2 + 1):
                visit(q + [t, x - t])
            for y in set(q):
                if y >= x:
                    r = q[:]
                    r.remove(y)
                    visit(r + [x - 1, y + 1])

    for s in range(1, (n if cap is None else cap) + 1):
        visit(balanced(n, s))
    return seen


def finite(n, stats):
    a = n - 3

    def maximum(j):
        return max(block(n, balanced(j, s)) for s in range(1, j + 1))

    U = maximum(n)
    if n == 7:
        shapes = {(3, (1, 1, 1, 1)), (3, (1, 1, 2))}
    else:
        opt = balanced(n, 5 if n <= 15 else (6 if n < 71 else 7))
        i = 4 if n == 11 else 0
        shapes = {(opt[i], opt[:i] + opt[i + 1 :])}
    (T,) = {deleted(n, x, q) for x, q in shapes}
    loss = n * n * (1 - F(T, U))
    assert loss >= F(45, 13) and (loss == F(45, 13)) == (n == 15)
    if n == 7:
        cut = T - 1
        assert T == 64 * 4**6 and F(T, maximum(5)) == F(64, 3) > (4 - F(4, 7)) ** 2
        assert 24 - 4 * F(2, 3) == F(64, 3)
        assert 40 - (5 - F(2, 3)) ** 2 < F(64, 3) and 24 - F(24, 7) < F(64, 3)
    else:
        cut = (n * n - 5) * U // (n * n)
        slack = F(T, maximum(n - 1)) - a
        assert T > cut and slack > 0 and T * (n * n + 8 * slack) > n * n * U
    if n == 63:
        assert loss == F(3904271, 912384)
    if n == 67:
        assert loss == F(6722542351, 1517620000)
    if n >= 71:
        assert F(50, 11) < loss < 5

    S = partitions_above(n, cut)
    hs = set()
    stats["orders"] += 1
    stats["partitions"] += len(S)
    for p in S:
        for x in set(p):
            q = list(p)
            q.remove(x)
            if x > 1:
                q.append(x - 1)
            hs.add(tuple(sorted(q)))
    stats["deletions"] += len(hs)
    hits = set()
    for p in hs:
        B = block(n, p)
        ds = [a + 4 * x for x in p]
        Z = prod(ds)
        H = reduced(n, p)
        assert H > 0 and all(4 * d * H > a * Z for d in ds)
        total = ((n + 1) * B - T) * a * Z * H
        thresh = total // B

        # All full/empty choices up to permutations of equal-sized parts.
        def choices(parts):
            terms = [(0, 0, 0, 0)]
            for j in sorted(set(parts)):
                z = Z // (a + 4 * j)
                terms = [
                    (s + t * j, v + t * j * z, w + t * j * j * z, u + t)
                    for s, v, w, u in terms
                    for t in range(parts.count(j) + 1)
                ]
            return terms

        for s, v, w, u in choices(p):
            if u >= 2:
                stats["corner"] += 1
                value = 16 * (s * Z - 4 * w) * H + a * (Z - 4 * v) ** 2
                if value <= thresh:
                    assert value * B == total and s == u == 2 and p[:2] == (1, 1)
                    hits.add((3, p[2:]))
        for j in set(p):
            if j < 2:
                continue
            q = list(p)
            q.remove(j)
            z = Z // (a + 4 * j)
            for s, v, w, u in choices(q):
                for b in {1, j - 1}:
                    stats["partial"] += 1
                    value = (
                        16 * ((s + b) * Z - 4 * (w + b * b * z)) * H
                        + a * (Z - 4 * (v + b * z)) ** 2
                    )
                    if value <= thresh:
                        assert value * B == total and s == 0 and b == j - 1
                        hits.add((j + 1, tuple(q)))
    assert hits == shapes


def spectrum():
    # Deviation centers for the three-square construction.
    for r in range(7):
        u = min(r, 7 - r)
        for extra in [0, 2]:
            t = [0, 0, u // 2] if not extra else [-1, 1, u // 2]
            z = [a for a in t for _ in range(2)] + [u % 2]
            if u != r:
                z = [1 - a for a in z]
            assert sum(z) == r and sum(a * (a - 1) // 2 for a in z) == extra
    assert {(a - 2) % 8 for a in [0, 4, 7]} == {2, 5, 6}
    within = -4 * F(7, 11) + F(7, 11) ** 2 / F(4, 11)
    between = F(7, 11) ** 2 / F(4, 11)
    assert [16 + 8 * within, 16 - 8 * within, 16 - 8 * between, 16 + 8 * between] == [
        F(x, 11) for x in (50, 302, 78, 274)
    ]
    assert F(274, 11) == F(78, 11) + 22 * F(98, 121)
    # Clear the common factor 2/121. Each generator is indispensable.
    generators = (49, 275, 429, 1661)
    for y in generators:
        possible = {0}
        for x in generators:
            if x != y:
                possible = {z + i * x for z in possible for i in range((y - z) // x + 1)}
        assert y not in possible
    print("SPECTRUM: minimal generators in units 2/121", generators)


def uniqueness():
    # A reverse balancing or a reverse split entering the runner-up
    # must lower the value strictly. Check the two six-part cases directly.
    for n in (63, 67):
        p = balanced(n, 6)
        assert all(block(n, balanced(n, i)) < block(n, p) for i in range(1, 6))
        f = [F(x, n - 3 + 4 * x) for x in p]
        h = 1 - sum(f)
        assert h + max(f) < F(1, 2) < h + 2 * min(f)
    # Strictly best shape at the start of each of the seven progressions.
    # The forward differences in stability_r2 then preserve strictness.
    for n in range(71, 99, 4):
        b = balanced(n, 7)
        choices = {}
        for i in range(7):
            for j in range(i + 1, 7):
                p = list(b)
                p[i] -= 1
                p[j] += 1
                choices[tuple(sorted(p))] = block(n, p)
        best = max(choices.values())
        winner = [p for p, x in choices.items() if x == best]
        assert len(winner) == 1
        if n == 75:
            U = block(n, b)
            assert F(n * n * (U - best), U) == F(5625, 10528)
    n = 71
    assert F(4 * n - 21, 11 * n - 21) + 2 * F(n - 13, 11 * n - 73) > F(1, 2)
    assert 1 - F(7 * n, 11 * n + 11) + F(n + 8, 11 * n + 11) < F(1, 2)
    print("RUNNER-UP: strict reverse step and unique neighboring partition")


def check_nonblock():
    uniqueness()
    large()
    stats = Counter()
    for n in range(7, 500, 4):
        finite(n, stats)
    assert stats == dict(orders=124, partitions=2553, deletions=4078, corner=144308, partial=759115)
    print("NON-BLOCK: finite bridge", dict(stats), "limit 50/11")
    spectrum()


if __name__ == "__main__":
    check_nonblock()
