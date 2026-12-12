"""Sharp one-coordinate bounds in orders 21, 22 and 23 with diagonal 23.

The distinguished pair has value -5 or 7. The objective is
D(H)^(24-j)/D(H minus the first endpoint)^(23-j). The weighted-diagonal
argument in the report reduces the other j-2 indices to clique components.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import isqrt

from exceptional_r2 import Ordinary, PEAKS, RECORD, partitions, positive_det

# Disjoint labels indicate distinct cliques, including at a repeated size.
CASES = {
    (21, -5): ((4, 4, 4, 3, 3, 1), (5,), (3, 4)),
    (21, 7): ((4, 4, 4, 4, 3), (), ()),
    (22, -5): ((4, 4, 3, 3, 3, 3), (2,), (0,)),
    (22, 7): ((4, 4, 4, 4, 3, 1), (5,), (5,)),
    (23, -5): ((4, 4, 4, 3, 3, 3), (3,), (4,)),
    (23, 7): ((4, 4, 4, 4, 3, 2), (5,), (5,)),
}


def value(j, z):
    p, U, V = CASES[j, z]
    groups = [i for i, t in enumerate(p) for _ in range(t)]
    A = [
        [23 if i == h else 3 if u == v else -1 for i, u in enumerate(groups)]
        for h, v in enumerate(groups)
    ]
    for chosen in (V, U):
        v = [3 if i in chosen else -1 for i in groups]
        if len(A) > len(groups):
            v.append(z)
        for row, t in zip(A, v):
            row.append(t)
        A.append(v + [23])
    assert len(A) == j
    d, r = divmod(positive_det(A), 4 ** (j - 1))
    e, s = divmod(positive_det([row[:-1] for row in A[:-1]]), 4 ** (j - 2))
    assert not r and not s and d > 0 and e > 0
    return Fraction(d ** (24 - j), e ** (23 - j))


@lru_cache(None)
def profiles(c):
    return [
        (sum(x), sum(i * i for i in x), x) for x in combinations_with_replacement((-1, 0, 1, 2), c)
    ]


def prove(j, goals):
    p = 23 - j
    stats = Counter()
    small = min(goals.values())
    for ordinary in partitions(j - 2):
        B = Ordinary(ordinary)
        E = B.E
        # The largest scaled Schur diagonal is bounded by E(6-S/4).
        M = 6 * E - B.b * sum(B.w) // 4
        G = B.H * small.denominator
        goal = small.numerator * E ** (p + 2)
        if G * M ** (p + 2) <= goal:
            continue
        sizes = Counter(ordinary)
        weights = [B.L * x // (x + 5) for x in sizes]
        stats["partitions"] += 1
        labels = []
        for f in product(*(profiles(k) for k in sizes.values())):
            u = sum(a * t[0] for a, t in zip(weights, f))
            v = sum(a * t[1] for a, t in zip(weights, f))
            d = 6 * E - B.b * v - (B.L - u) ** 2
            assert d <= M
            if d * G * M ** (p + 1) <= goal:
                continue
            labels.append((d, B.L - u, tuple(x[2] for x in f)))
        labels.sort(reverse=True)
        stats["profiles"] += len(labels)
        for i, (x, mu, f) in enumerate(labels):
            if G * x ** (p + 2) <= goal:
                break
            for y, nu, g in labels[i:]:
                # x>=y permits the more favorable of the two assignments
                # of the endpoint to be deleted.
                if G * x ** (p + 1) * y <= goal:
                    break
                lo = sum(
                    a * sum(v * r for v, r in zip(U, reversed(V))) for a, U, V in zip(weights, f, g)
                )
                hi = sum(a * sum(v * r for v, r in zip(U, V)) for a, U, V in zip(weights, f, g))
                assert lo <= hi
                stats["pairs"] += 1
                for z, peak in goals.items():
                    t = (z + 1) // 4
                    gap = max(0, lo * B.b + mu * nu - t * E, t * E - hi * B.b - mu * nu)
                    val = x * y - gap * gap
                    if val > 0:
                        assert (
                            B.H * val ** (p + 1) * peak.denominator
                            <= peak.numerator * E ** (p + 2) * y**p
                        ), (j, z, ordinary, f, g)
    return stats


def check_anchors():
    floors = {21: (661451585, 648617858), 22: (675605589, 667956426), 23: (692178263, 688832869)}
    for z in (-5, 7):
        w = Fraction(23, 3)
        assert w * 23 > z * z and w + 23 - 2 * z < 3 * (w * 23 - z * z)
    for j in (21, 22, 23):
        goals = {z: value(j, z) for z in (-5, 7)}
        assert tuple(isqrt(int(v)) for v in goals.values()) == floors[j]
        if j == 21:
            assert max(goals.values()) < RECORD**2 - 1
        if j == 23:
            assert goals[-5] == PEAKS[1] and goals[7] == 474490722656250000
        stats = prove(j, goals)
        print(
            "WEIGHTED",
            j,
            "maxima at -5 and 7",
            *goals.values(),
            "root floors",
            floors[j],
            "tests",
            dict(stats),
            flush=True,
        )


if __name__ == "__main__":
    check_anchors()
