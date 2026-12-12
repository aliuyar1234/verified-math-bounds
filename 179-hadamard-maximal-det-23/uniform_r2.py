"""Exact finite classifications for the sign stability gap.

A binary graph is stored as its classes of equal closed neighborhoods.
The labels on the vertices of that quotient are positive integer sizes.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import isqrt, gcd, prod

from nonblock_r2 import partitions_above, deleted
from stability_r2 import balanced, block, hilbert


def canonical(r, L):
    # Recompute twins after every replacement. Each quotient component has
    # only a few vertices, so try every permutation within that component.
    groups = {}
    for i, row in enumerate(L):
        groups.setdefault(tuple(row), []).append(i)
    p = [g[0] for g in groups.values()]
    s = [sum(r[i] for i in g) for g in groups.values()]
    A = [[L[i][j] for j in p] for i in p]
    pieces = []
    left = set(range(len(s)))
    while left:
        f = [left.pop()]
        for i in f:
            adjacent = [j for j in left if A[i][j] == 3]
            left.difference_update(adjacent)
            f.extend(adjacent)
        pieces.append(
            min(
                (tuple(s[i] for i in q), tuple(A[i][j] for u, i in enumerate(q) for j in q[:u]))
                for q in permutations(f)
            )
        )
    return tuple(sorted(pieces))


def matrix(shape):
    sizes = tuple(x for r, w in shape for x in r)
    L = [[-1] * len(sizes) for i in sizes]
    off = 0
    for r, packed in shape:
        values = iter(packed)
        for i in range(off, off + len(r)):
            L[i][i] = 3
            for j in range(off, i):
                L[i][j] = L[j][i] = next(values)
        off += len(r)
    return sizes, L


def add(r, L, chosen):
    labels = []
    weights = []
    edges = []
    for i, (x, k) in enumerate(zip(r, chosen)):
        for y, b in ((k, 3), (x - k, -1)):
            if y:
                weights.append(y)
                labels.append(i)
                edges.append(b)
    A = [[L[i][j] for j in labels] + [z] for i, z in zip(labels, edges)]
    return canonical(weights + [1], A + [edges + [3]])


def quotient(a, r, L):
    # C = aI + L diag(r). Compute h=det(C) and R=h C^(-1)L.
    m = len(r)
    C = [[a * (i == j) + x * y for j, (x, y) in enumerate(zip(row, r))] for i, row in enumerate(L)]
    v = [c + l for c, l in zip(C, L)]
    h = 1
    for i in range(m):
        e = v[i][i]
        assert e > 0
        for j in range(m):
            if i != j:
                t = v[j][i]
                nums = [e * x - t * y for x, y in zip(v[j], v[i])]
                assert all(x % h == 0 for x in nums)
                v[j] = [x // h for x in nums]
        h = e
    R = [row[m:] for row in v]
    assert list(zip(*R)) == list(map(tuple, R))
    assert all(
        sum(x * y for x, y in zip(c, s)) == h * L[i][j]
        for i, c in enumerate(C)
        for j, s in enumerate(R)
    )
    return h, R


def extensions(n, parent, cut, U, W, stats):
    r, L = matrix(parent)
    a = n - 3
    assert min(r) >= 1 and sum(r) == n - 1
    m = len(r)
    h, R = quotient(a, r, L)
    assert n >= 2 + m
    scale = a ** (n - 2 - m)
    goal = cut // scale
    gap = (U if m == len(parent) else W) // scale - goal
    if gap <= 0:
        return
    assert all(R[i][i] > 0 for i in range(m) if r[i] > 1)
    choices = []
    prev = [False] * m
    for i, s in enumerate(r):
        if i and s == r[i - 1]:
            prev[i] = all(L[i][j] == L[i - 1][j] for j in range(m) if j not in (i, i - 1))
        opts = []
        for k in range(s + 1):
            t = 4 * k - s
            loss = 16 * k * (s - k) * R[i][i]
            if loss < gap:
                opts.append((k, t, loss, t * t * R[i][i] - 8 * h * k))
        choices.append(opts)
    indices = [0] * m
    sums = [0] * m

    def visit(i, rem, v):
        if i == m:
            stats["profiles"] += 1
            if v > goal:
                stats["high"] += 1
                yield add(r, L, indices), v * scale
            return
        bottom = indices[i - 1] if prev[i] else 0
        linear = 2 * sum(R[i][j] * sums[j] for j in range(i))
        for k, t, loss, d in choices[i]:
            if k >= bottom and loss < rem:
                indices[i] = k
                sums[i] = t
                yield from visit(i + 1, rem - loss, v + d + linear * t)

    yield from visit(0, gap, h * (a * n - (n - 1)))


def run(n, stats):
    U = (
        block(n, balanced(n, 7))
        if n >= 63
        else max(block(n, balanced(n, i)) for i in range(1, n + 1))
    )
    ratio = F(n * n - 6, n * n)
    cut = U * ratio.numerator // ratio.denominator
    prev = max(block(n, balanced(n - 1, i)) for i in range(1, n if n < 39 else 9))
    assert 8 * ratio * (ratio * U / prev - n + 3) > 6
    peak = list(balanced(n, 5 if n <= 15 else (6 if n < 71 else 7)))
    t = peak.pop(-1 if n == 11 else 0)
    W = deleted(n, t, tuple(peak))
    assert W > cut
    # For n>=39 any balanced split with s>=9 has a strictly improving
    # merge for both j=n,n-1. The reverse search still tests extra parts.
    if n >= 39:
        assert all(2 * (s - 2) * (n - 1) > s * (n + 1) + 4 * (n - 1) for s in range(9, n + 1))
    parts = partitions_above(n, cut, cap=8 if n >= 39 else None)
    vals = {tuple(((x,), ()) for x in p): block(n, p) for p in parts}
    queue = list(vals)
    seen = set()
    stats["orders"] += 1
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
            for C, D in extensions(n, H, cut, U, W, stats):
                if C in vals:
                    assert vals[C] == D
                else:
                    s, A = matrix(C)
                    assert len(s) > len(C) and D > cut
                    assert D == (n - 3) ** (n - len(s)) * quotient(n - 3, s, A)[0]
                    if n >= 39:
                        missing = 0
                        for z, c in C:
                            entries = iter(c)
                            missing += sum(
                                x * y for i, x in enumerate(z) for y in z[:i] if next(entries) == -1
                            )
                        assert missing == 1
                    queue.append(C)
                    vals[C] = D
                    stats["nonblocks"] += 1
    stats["graphs"] += len(vals)
    squares = []
    for shape, d in vals.items():
        if isqrt(d) ** 2 == d:
            assert all(len(r) == 1 for r, v in shape), (n, shape)
            squares.append((n, matrix(shape)[0]))
    return sorted(squares)


def failed_symbol(n, p, q):
    trace = [1]
    done = []
    for s in p:
        trace.extend(block(n, done + [i]) for i in range(1, s + 1))
        done.append(s)
    return prod(hilbert(x, -y, q) for x, y in zip(trace, trace[1:])) == -1


def check_gap():
    # The seven-block regime starts at 63. We also check orders 11 to 59.
    stats = Counter()
    squares = []
    for n in range(11, 600, 4):
        squares.extend(run(n, stats))
    print("UNIFORM SIGN GAP:", dict(stats), "squares", squares, flush=True)
    assert stats == {
        "orders": 148,
        "parts": 4130,
        "cores": 8460,
        "profiles": 2277777,
        "high": 18483,
        "nonblocks": 963,
        "graphs": 5093,
    }
    assert squares == [
        (15, (1, 2, 3, 3, 3, 3)),
        (15, (3, 3, 3, 3, 3)),
        (83, (8, 12, 12, 12, 13, 13, 13)),
        (91, (13,) * 7),
        (147, (21,) * 7),
        (183, (25, 25, 25, 27, 27, 27, 27)),
        (399, (57,) * 7),
        (511, (73,) * 7),
    ]
    for n, p in squares:
        if n == 511:
            continue
        if n == 183:
            x, y = min(p), max(p)
            assert x % 2 and gcd(x, y) == 1 and x * y > n - 3 + 3 * x
            assert block(n, p) == 180**176 * 280**3 * 288**4 * 5 // 14
            assert all(not failed_symbol(n, p, l) for l in (2, 3, 5, 7))
        else:
            assert failed_symbol(n, p, {15: 2, 83: 2, 91: 2, 147: 3, 399: 11}[n])
    U7 = max(block(7, balanced(7, j)) for j in range(1, 8))
    assert U7 == 84 * 4**6 and 7 * 7 * (1 - F(9**2, 84)) == F(7, 4)
    row = (0, 0, 1, 0, 1, 1)
    d = sum(
        (-1) ** sum(p[i] > p[j] for i in range(6) for j in range(i + 1, 6))
        * prod(row[(i + p[i]) % 6] for i in range(6))
        for p in permutations(range(6))
    )
    assert abs(d) == 9
    assert 3 * 3**5 == 729 > 6 * 121 and 9 * 11**2 > 15**2
    assert block(11, (1,) * 11) == 12**10


if __name__ == "__main__":
    check_gap()
