"""Finite dimension bounds for differences of sign rows, modulo five.

This module also checks omitted candidates independently on a greedy chain
of principal submatrices of each full Gram. No compiled tables are imported.
"""

from functools import lru_cache
from itertools import combinations, product
from collections import Counter

from signs_r2 import compress, compressed_inverse, divided


@lru_cache(None)
def lift(z):
    """One integral zero-sum lift of the coordinates on a class."""
    values = sorted(z + ((-sum(z)) % 5,))
    for j in range(1, sum(values) // 5 + 1):
        values[-j] -= 5
    assert sum(values) == 0
    return sum(a * a for a in values), max(map(abs, values)), sum(map(abs, values))


def admissible(p, z):
    for scalar in (1, 2):
        a, b, c = 0, 0, 0
        start = 0
        for d in p:
            x, y, w = lift(tuple(scalar * u % 5 for u in z[start : start + d]))
            a += x
            b = max(b, y)
            c += w
            start += d
        if a % 10 or a < 10 * b or c < 10:
            return False
    return True


def lines(p):
    for i in range(sum(p)):
        for v in product(range(5), repeat=sum(p) - 1 - i):
            z = (0,) * i + (1,) + v
            if admissible(p, z):
                yield z


def check_rank_constants():
    # Entries are numbers of independent formal differences in each
    # class. A zero direction is always excluded in this projective list.
    for p in [
        (1,),
        (1, 1),
        (2,),
        (1, 1, 1),
        (2, 1),
        (3,),
        (2, 1, 1),
        (2, 2),
        (3, 1),
        (4,),
        (3, 2),
        (4, 1),
        (5,),
        (6,),
    ]:
        assert not list(lines(p)), p
    for p, expected in [((2, 2, 2), 324), ((2, 2, 1, 1), 432)]:
        a = list(lines(p))
        assert len(a) == expected
        allowed = {tuple(s * x % 5 for x in z) for z in a for s in range(1, 5)}
        for u, v in combinations(a, 2):
            assert not all(
                tuple((x + t * y) % 5 for x, y in zip(u, v)) in allowed for t in range(1, 5)
            )
    print("MOD 5: 14 independent patterns, two plane obstructions checked")


def bound(sizes):
    ds = sorted((z - 1 for z in sizes if z > 1), reverse=True)
    t = sum(ds)
    a, b = (ds + [0, 0])[:2]
    if a >= 6:
        return 6
    if a + b >= 5 or (t >= 6 and b >= 2):
        return 5
    if t >= 4 and a >= 2:
        return 4
    return min(t, 3)


def witt(G):
    # Independent route: choose independent columns of the original Gram
    # over F_5 by ordinary elimination, then take the determinant of their
    # principal minor. This avoids symmetric pivoting and compressed data.
    vec = {}
    ids = []
    for j, c in enumerate(G):
        v = [x % 5 for x in c]
        for i, b in vec.items():
            if v[i]:
                v = [(u - v[i] * w) % 5 for u, w in zip(v, b)]
        if any(v):
            i = next(k for k, u in enumerate(v) if u)
            z = pow(v[i], -1, 5)
            vec[i] = [x * z % 5 for x in v]
            ids.append(j)
    r = len(ids)
    A = [[G[i][j] % 5 for j in ids] for i in ids]
    det = 1
    for j in range(r):
        i = next(i for i in range(j, r) if A[i][j])
        if i != j:
            A[i], A[j] = A[j], A[i]
            det = -det
        det = det * A[j][j] % 5
        for i in range(j + 1, r):
            if A[i][j]:
                v = A[i][j] * pow(A[j][j], -1, 5)
                A[i] = [(a - v * b) % 5 for a, b in zip(A[i], A[j])]
    assert det % 5
    return (23 - r) // 2 - (r % 2 and det % 5 in (2, 3))


def fails(G, ids, extra):
    H = [[G[i][j] for j in ids] for i in ids]
    groups = {}
    for i in ids:
        v = tuple(G[i][j] - 20 * (i == j) for j in ids)
        groups.setdefault(v, []).append(i)
    cap = witt(H)
    if bound(map(len, groups.values())) > cap:
        return True
    for a in extra:
        pieces = [k for g in groups.values() for k in Counter(G[a][j] for j in g).values()]
        if len(pieces) > len(groups) and bound(pieces) >= cap:
            return True
    return False


def greedy_chain(G, k):
    """Return one maximum order-21 minor, then two greedy deletions."""
    sizes, A, groups = compress(G)
    R = compressed_inverse(sizes, A, k)
    label = {v: i for i, g in enumerate(groups) for v in g}
    d = k * k
    ids = list(range(23))
    K = [[divided(d * (i == j) + R[label[i]][label[j]], 5) for j in ids] for i in ids]
    i, j = max(
        combinations(ids, 2), key=lambda a: K[a[0]][a[0]] * K[a[1]][a[1]] - K[a[0]][a[1]] ** 2
    )
    chosen = [i, j]
    for _ in range(4):
        if not chosen:
            chosen.append(max(ids, key=lambda i: K[i][i]))
        a = chosen.pop(0)
        ids.remove(a)
        e = K[a][a]
        for i in ids:
            for j in ids:
                K[i][j] = divided(e * K[i][j] - K[i][a] * K[a][j], d)
        d = e
        if len(ids) <= 21:
            yield tuple(ids), tuple(i for i in range(23) if i not in ids), d


def rank_obstruction(G, k):
    for ids, extra, d in greedy_chain(G, k):
        if fails(G, ids, extra):
            return len(ids)
    return 0
