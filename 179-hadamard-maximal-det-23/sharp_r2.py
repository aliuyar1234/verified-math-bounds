"""Sharp uniform sign stability in §7.10. Exact, single-process replay."""

# ruff: noqa: E402
import sys

sys.dont_write_bytecode = True
from uniform_r2 import matrix, canonical, quotient, add
from nonblock_r2 import partitions_above
from time import monotonic_ns
from fractions import Fraction as F
from math import gcd, isqrt, prod
from stability_r2 import block, reduced, balanced, differences, hilbert
from itertools import combinations_with_replacement
from collections import Counter


if not __debug__:
    raise RuntimeError("Run without -O")


def constants():
    # The polynomial table for r=0,...,6 for the 13/n^2 loss.
    for n0 in range(351, 379, 4):
        for s in range(1, 7):
            values = []
            for n in range(n0, n0 + 11 * 28, 28):
                a = n - 3
                d = a + F(4 * n, s)
                v = reduced(n, balanced(n, 7))
                values.append((n * n - 13) * v - n * n * a ** (7 - s) * d ** (s - 1) * (d - n))
            coeffs = differences(values)
            assert coeffs[0] > 0 and min(coeffs) >= 0 and coeffs[-1] == 0
    N = 350
    A = 1 - F(3, N)
    rho = 1 - F(13, N * N)
    D = F(11, 7) - F(3, N)
    lo, hi = F(122, 1000), F(163, 1000)
    L, H = F(12, 100), F(166, 1000)
    h0, h1 = F(36, 100), F(37, 100)
    low = D - F(32, N)
    assert low >= A + 4 * L
    assert 1 - 1 / D > h0 and 1 / D < 1
    assert F(6, 7) * 54 < 7**2 and F(10, 7) * 54 < 9**2
    assert F(12, 7) + 4 * 13 < 54 and F(1, 7) - F(7, N) > lo and F(1, 7) + F(7, N) < hi
    assert F(1, 7) - F(8, N) >= L and F(1, 7) + F(8, N) < H
    assert 54 + 2 + 4 * 7 < 85
    # h <= 4/11 at full size and <=.37 also after a deletion.
    assert 4 * 85 / (D * D * (A + 4 * L)) < 3 * N * F(49, 121)
    assert F(4, 11) + 1 / (N * D**2) < h1
    assert 1 + 4 * hi < F(1653, 1000)
    merge = 16 * (lo * N - 1) * (F(1, 2) - F(4, 11) - hi / (A + 4 * hi)) / ((1 + 4 * hi) * F(4, 11))
    assert rho * merge > 13
    fsum1 = F(2, 11) - F(9, N) / (D * (A + 4 * L))
    fsum2 = F(1, 11) + lo / (1 + 4 * lo)
    assert 16 * rho * (h0 - F(1, 2) + fsum1) / (F(11, 7) ** 2 * F(4, 11)) > F(1, 2)
    assert 16 * rho * (h0 - F(1, 2) + fsum2) / ((1 + 4 * hi) ** 2 * F(4, 11)) > F(1, 2)
    # Precision of the inverse and the curvature term.
    small_d, u = A + 4 * L, 1 + 4 * H
    K = F(3, 2)
    assert 2 * h0 * small_d > 1
    assert 4 / (A * small_d) - 1 / (h1 * small_d * small_d) < K and 1 / (h0 * small_d * small_d) < K
    assert 16 * (4 / u - 1 / (h0 * u * u)) > 22
    # Perturbations. Round the square root upward by < 1/1000.
    for m in range(1, 13):
        R = (isqrt(32 * m * 10**6) + 1) * F(1, 1000)
        norm = (1 / A + 2 * m * K / N) * R / N
        gamma = (16 - 16 * K * (m + 1) / (A * N) - 32 * m * K * K / N**2) * (
            1 - 2 * norm / 3
        ) - 8 * K
        assert norm < 1 and gamma > 0
        if m >= 4:
            assert m * gamma * rho > 13, (m, gamma)
    # Rounding one profile. The nearest corner fills exactly one class.
    assert 3 / A + 3 * K < F(76, 10)
    assert 13 + 8 * F(76, 10) ** 2 * 3 / N < 17
    assert 22 * (L / 2) * 13 > 17
    assert 22 * (L - F(12, N)) * 10 > 17
    f = L / (1 + 4 * L)
    g = H / (A + 4 * H)
    assert f > F(81, 1000) and g < F(101, 1000)
    assert 16 * f * (F(1, 2) - h1 - g) / h1 > F(9, 100)
    assert 16 * (2 * f - g) * (h0 - F(1, 2) + 3 * f) / h1 > F(9, 100)
    assert F(9, 100) * (1 - 9 / (L * N)) > F(17, N)
    # The two-sided estimate. m<=3 and the minimum positive degree is 1 or 2.
    assert A - 3 * hi - F(10, N) > F(47, 100) and 1 + 4 * hi + F(10, N) < 2
    assert 1 + 8 * hi + F(120, N) < F(27, 10)
    assert F(47, 100) - F(6, N) > F(67, 100) ** 2
    for degree, dirty in ((1, 6), (2, 3)):
        lower = 3 * (lo - F(dirty, N)) * F(67, 100) - 3 * F(dirty, N) * (
            1 if degree == 1 else F(3, 2)
        )
        assert lower > 0 and lower**2 > 2 * F(27, 10) * degree / N
    print("SHARP GAP: 42 polynomial and all perturbation comparisons passed", flush=True)


def partition_check():
    # Every square surviving the large-order estimate up to the
    # point at which the 1/(100n) theorem is already stronger.
    groups = [[] for i in range(7)]
    for v in combinations_with_replacement(range(-6, 8), 7):
        r = sum(v)
        if 0 <= r <= 6 and 7 * sum(x * x for x in v) - r * r < 7 * 54:
            groups[r].append(v)
    assert list(map(len, groups)) == [317, 331, 342, 344, 344, 342, 331]
    squares = []
    stats = Counter()
    for n in range(351, 1300, 4):
        q, r = divmod(n, 7)
        V = reduced(n, balanced(n, 7))
        for v in groups[r]:
            s = tuple(q + x for x in v)
            d = reduced(n, s)
            stats["tried"] += 1
            if (n * n - 13) * V >= n * n * d:
                continue
            stats["high"] += 1
            if isqrt(d) ** 2 == d:
                stats["square"] += 1
                squares.append((n, s))
    assert squares == [
        (399, (57,) * 7),
        (511, (73,) * 7),
        (579, (81,) * 4 + (85,) * 3),
        (931, (133,) * 7),
        (1099, (157,) * 7),
    ]
    assert gcd(81, 85) == 1 and 81 * 85 > 579 - 3 + 3 * 81
    assert stats == {"tried": 79934, "high": 28782, "square": 5}
    print("SHARP GAP: upper finite range", dict(stats), squares, flush=True)


def extensions(n, parent, cut, stats):
    r, L = matrix(parent)
    m = len(r)
    a = n - 3
    h, R = quotient(a, r, L)
    assert n >= m + 2
    scale = a ** (n - m - 2)
    goal = cut // scale
    assert all(R[i][i] > 0 for i in range(m) if r[i] > 1)
    # Represent the quadratic as value at zero and the exact
    # one- and two-coordinate differences.
    init = h * (a * n - (n - 1)) + sum(x * y * z for x, row in zip(r, R) for y, z in zip(r, row))
    linear = [-8 * (h + sum(x * y for x, y in zip(row, r))) for row in R]
    corner = [x * (y + 16 * x * row[i]) for i, (x, y, row) in enumerate(zip(r, linear, R))]
    prev = [
        i > 0
        and s == r[i - 1]
        and all(L[i][j] == L[i - 1][j] for j in range(m) if j not in (i, i - 1))
        for i, s in enumerate(r)
    ]
    # Enumerate corners. Only actual quotient automorphisms give order tests.
    v = [0] * m

    def corners(i, z):
        stats["corners"] += 1
        if z > goal:
            yield tuple(v), z
        for j in range(i, m):
            if prev[j] and v[j - 1] == 0:
                continue
            t = sum(R[j][j0] * v[j0] for j0 in range(i))
            v[j] = r[j]
            yield from corners(j + 1, z + corner[j] + 32 * r[j] * t)
            v[j] = 0

    hit = list(corners(0, init))
    if not hit:
        return
    stats["good"] += len(hit)
    # For any high extension at least one of its rounding corners has
    # enough surplus to pay for all the chord penalties.
    indices = [0] * m

    def inserts(i, rem, z):
        if all(
            not prev[j] or u[j - 1] != u[j] or indices[j - 1] >= indices[j] for j in range(1, m)
        ):
            stats["profiles"] += 1
            if z > goal:
                stats["high"] += 1
                yield add(r, L, indices), z * scale
        for j in range(i, m):
            x = r[j]
            if x < 2 or 16 * R[j][j] * (x - 1) >= rem:
                continue
            old = indices[j]
            t = linear[j] + 32 * sum(c * k for c, k in zip(R[j], indices))
            for y in range(1, x):
                loss = 16 * R[j][j] * y * (x - y)
                if loss >= rem:
                    continue
                indices[j] = y
                yield from inserts(
                    j + 1, rem - loss, z + (y - old) * (t + 16 * R[j][j] * (y - old))
                )
            indices[j] = old

    # Choosing the highest contributing corner, all tied coordinates
    # interchangeable by an actual transposition can be permuted so
    # that corner has its selected entries first. The profile itself
    # need only be sorted within equal choices of that corner.
    for u, z in hit:
        indices[:] = u
        yield from inserts(0, z - goal, z)


def near_squares(n, stats):
    def best(j):
        return max(block(n, balanced(j, i)) for i in range(1, j + 1))

    U = best(n)
    ratio = 1 - F(13, n * n)
    # Strict inequalities cover scores 7 and above by the ordinary
    # deletion bound and negative scores through -5 by the stronger
    # bound on the sum of the two deleted profiles.
    assert ratio * U > (n - 3) * best(n - 1) and 16 * ratio > 13
    assert ratio * U > 3 * n * F(n * (n - 3), n - 1) ** (n - 1)
    w = F(2 * (n - 2), 3 * n)
    v = ratio * U / best(n - 2)
    assert 4 * ratio * (v / (n - 5 - w) - (n - 1 - w)) > 13
    if n >= 39:
        assert all(2 * (s - 2) * (n - 1) > s * (n + 1) + 4 * (n - 1) for s in range(9, n + 1))
    cut = U * ratio.numerator // ratio.denominator
    parts = partitions_above(n, cut, cap=8 if n >= 39 else None)
    vals = {tuple(((x,), ()) for x in p): block(n, p) for p in parts}
    queue = list(vals)
    seen = set()
    stats["parts"] += len(parts)
    for G in queue:
        r, L = matrix(G)
        for i, size in enumerate(r):
            if size == 1:
                continue
            d = list(r)
            d[i] -= 1
            H = canonical(d, L)
            if H in seen:
                continue
            seen.add(H)
            stats["cores"] += 1
            for C, D in extensions(n, H, cut, stats):
                if C in vals:
                    assert vals[C] == D
                else:
                    s, A = matrix(C)
                    assert len(s) > len(C) and D > cut
                    assert D == (n - 3) ** (n - len(s)) * quotient(n - 3, s, A)[0]
                    vals[C] = D
                    queue.append(C)
    stats["graphs"] += len(vals)
    return sorted((d, shape) for shape, d in vals.items() if isqrt(d) ** 2 == d)


def pivot_list(n, shape):
    r, L = matrix(shape)
    a = n - 3
    d = [1]
    for i, x in enumerate(r):
        for j in range(1, x + 1):
            s = r[:i] + (j,)
            C = [row[: i + 1] for row in L[: i + 1]]
            h = quotient(a, s, C)[0]
            d.append(h * a ** (sum(s) - len(s)))
    return d


def nonsingular(L):
    v = [list(map(F, row)) for row in L]
    for i in range(len(v)):
        h = next((h for h in range(i, len(v)) if v[h][i]), None)
        if h is None:
            return False
        v[i], v[h] = v[h], v[i]
        for j in range(i + 1, len(v)):
            z = v[j][i] / v[i][i]
            v[j] = [x - z * y for x, y in zip(v[j], v[i])]
    return True


def necessary(n, r, s):
    for x in set(r):
        target = x * (n - 3 + 3 * x)
        values = {0}
        for y in s:
            legal = {y * v * v for v in range(-x, x + 1, 2) if (y * v + x * y) % (2 * x) == 0}
            values = {a + b for a in values for b in legal if a + b <= target}
        if target not in values:
            return False
    return True


def square_test(n, squares, outcomes):
    pending = {}
    for D, shape in squares:
        d = pivot_list(n, shape)
        assert d[-1] == D and isqrt(D) ** 2 == D
        assert isqrt(D) % (2 ** (n - 1)) == 0
        k = isqrt(D) // 2 ** (n - 1)
        if k <= {11: 320, 15: 25515}.get(n, 0):
            outcomes["within"] += 1
            continue
        r, L = matrix(shape)
        p = next(
            (
                p
                for p in (
                    2,
                    3,
                    5,
                    7,
                    11,
                    13,
                    17,
                    19,
                    23,
                    29,
                    31,
                    37,
                    41,
                    43,
                    47,
                    53,
                    59,
                    61,
                    67,
                    71,
                    73,
                    79,
                    83,
                    89,
                    97,
                    101,
                    103,
                )
                if prod(hilbert(x, -y, p) for x, y in zip(d, d[1:])) < 0
            ),
            0,
        )
        if p:
            outcomes["local" + str(p)] += 1
        else:
            pending.setdefault(D, []).append((r, L))
    for D, opts in pending.items():
        for r, L in opts:
            if all(
                nonsingular(L)
                and nonsingular(M)
                and (len(r) != len(s) or not (necessary(n, r, s) and necessary(n, s, r)))
                for s, M in opts
            ):
                outcomes["class sums"] += 1
                continue
            k = isqrt(D) // 2 ** (n - 1)
            if n == 79 and len(opts) == 1:
                assert r == (1,) + (13,) * 6
                assert all(
                    t == 4 * (i == j) - 1 for i, row in enumerate(L) for j, t in enumerate(row)
                )
                d = n - 3 + 4 * 13
                assert d == 128 and isqrt(d) ** 2 != d and (r.count(13) - 1) % 2 == 1
                outcomes["odd eigenspace"] += 1
                continue
            if n == 23 and k == 703125000 and sorted(r) == [1, 1, 1, 5, 5, 5, 5]:
                # Also check the hypotheses of the direct small-block proof.
                assert all(nonsingular(B) for p, B in opts)
                same = [(p, B) for p, B in opts if len(p) == 7]
                assert len(same) == 2
                assert all(p == (1, 1, 1, 5, 5, 5, 5) for p, B in same)
                assert all(B[i][j] == -1 for p, B in same for i in range(3, 7) for j in range(i))
                assert sorted(
                    sum(B[i][j] == 3 for i in range(3) for j in range(i)) for p, B in same
                ) == [0, 2]
                for u in (-3, -1, 1, 3):
                    assert (isqrt(64 + (u - 1) ** 2) ** 2 == 64 + (u - 1) ** 2) == (u == 1)

                from signs_r2 import solve

                v = [i for i, x in enumerate(r) for j in range(x)]
                A = [
                    [(n - 3) * (i == j) + L[x][y] for j, y in enumerate(v)] for i, x in enumerate(v)
                ]
                why, X = solve(A, k)
                assert X is None and why in {"moment", "pair"}
                outcomes[why] += 1
            else:
                raise AssertionError(("unresolved square", n, r, L))


def witness():
    rows = """-------++--
---------++
-++++--+-+-
-++++---+-+
-++--+++--+
-++--++-++-
++-+-+-----
++--+-+----
+-++--+----
+-+-++-----
---++++----""".split()
    ids = [0, 0, 1, 1, 2, 2, 3, 3, 3, 3, 3]
    assert len(rows) == len(ids) == 11
    for i, x in enumerate(rows):
        assert len(x) == 11 and set(x) <= {"+", "-"}
        for j, y in enumerate(rows):
            assert (
                sum(1 if a == b else -1 for a, b in zip(x, y))
                == 8 * (i == j) + 4 * (ids[i] == ids[j]) - 1
            )
    assert block(11, (2, 2, 2, 5)) == 4**10 * 320**2
    for n, k, constant in ((11, 320, F(363, 28)), (15, 25515, F(675, 52))):
        U = max(block(n, balanced(n, i)) for i in range(1, n + 1))
        assert n * n * (1 - F(4 ** (n - 1) * k**2, U)) == constant
    assert F(363, 28) < F(675, 52) < 13 and F(13, 1303) < F(1, 100)


def asymptotic_checks():
    # The limiting partition, trace and profile constants of §7.11.
    vals = [(1 + F(4, s)) ** (s - 1) * F(4, s) for s in range(1, 8)]
    assert max(vals[:-1]) < vals[-1]
    h, f, d = F(4, 11), F(1, 11), F(11, 7)
    assert 16 * F(1, 7) * (F(1, 2) - h - f) / (d * h) == F(2, 11)
    assert 8 * (h - F(1, 2) + 2 * f) / (d * d * h) == F(49, 121)
    K = 4 / d - 1 / (h * d * d)
    assert K == F(63, 44) > 1 / (h * d * d)
    assert 16 - 8 * K == F(50, 11) and 16 * K == F(252, 11)
    for s in [F(1, 18), F(1, 7)]:
        assert s * (50 - 252 * s) / 11 == F(2, 11)
    assert F(1, 18) + F(1, 14) < F(1, 7)
    for S in range(3):
        for P in range(2):
            # P=sum p_i^2. The identity has degrees 2 in S and 1 in P.
            cost = -1 + F(16, 7) * S - F(64, 77) * P + (1 - 4 * f * S) ** 2 / h
            first = -1 + 16 * f + (1 - 4 * f) ** 2 / h
            assert cost - first == F(2, 11) * (1 - 3 * S + 2 * S * S + F(32, 7) * (S - P))
    assert F(121, 7) * F(2, 11) == F(22, 7)
    assert 11 * 16 < 14**2 and F(15 + 14, 49) * F(22, 7) < 2
    for r in range(1, 6):
        w = 6 - r
        assert 4 * r * w >= 22 or 4 * r**4 * w > (22 - 4 * r * w) ** 2
    # Eliminate R^2 and 2 epsilon R from (epsilon R + Delta + 4)^2;
    # all identities have degree at most two in each variable.
    for r in range(1, 7):
        s = 7 - r
        for k in range(3):
            for delta in range(3):
                x = k * delta
                y = (k - 1) * delta
                N = r * x + s * y
                b = 4 * x - 4 * s * (k - 1) - 3
                c = 4 * y + 4 * r * k - 3
                twice = 7 * k - s - 4 - delta
                assert c - b == 4 * twice + 16
                assert b + twice * (delta + 4) + (delta + 4) ** 2 == N - 3 + 4 * x + 4 * r * k
    assert 15**2 - 16 * 11 == 49 and 11**2 - 4 * 11 > 0
    print("ASYMPTOTIC GAP: all exact limiting constant and quadratic identities passed", flush=True)


def main():
    start = monotonic_ns()
    constants()
    asymptotic_checks()
    partition_check()
    witness()
    counts = Counter()
    outcomes = Counter()
    for n in range(11, 350, 4):
        stats = Counter()
        squares = near_squares(n, stats)
        local = Counter()
        square_test(n, squares, local)
        assert sum(local.values()) == len(squares)
        print(n, dict(stats), "squares", len(squares), dict(local), flush=True)
        counts.update(stats)
        outcomes.update(local)
    print("TOTAL", dict(counts), sum(outcomes.values()), dict(outcomes), flush=True)
    assert counts == {
        "parts": 12076,
        "cores": 115682,
        "corners": 34169586,
        "good": 319263,
        "profiles": 2239763,
        "high": 404700,
        "graphs": 68994,
    }
    assert outcomes == {
        "within": 5,
        "local2": 21,
        "local3": 4,
        "class sums": 7,
        "local5": 4,
        "moment": 1,
        "pair": 1,
        "odd eigenspace": 1,
    }
    print(
        "PASS: sharp c=363/28, all orders 3 mod 4 from 11. Elapsed ms",
        (monotonic_ns() - start) // 1000000,
    )


if __name__ == "__main__":
    main()
