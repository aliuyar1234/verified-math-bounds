"""Sharp extrema with at least one, two or three exceptional pairs, n=23.

No catalogue data or C++ code. A maximizing Gram has a disjoint union of
whole true-twin cliques outside the marked pairs. Only 2 to 6 distinguished
rows are left. All Schur entries are scaled integers with one denominator.
"""

from collections import Counter, defaultdict
from itertools import product, combinations_with_replacement
from math import isqrt, lcm
from fractions import Fraction

from stability_r2 import block

PEAKS = (0, 479110748291015625, 456242187500000000, 436642578125000000)
RECORD = 662671875


def ceiling(x, y):
    return (x + y - 1) // y


def partitions(n, maximum=23):
    if not n:
        yield ()
    for t in range(1, min(n, maximum) + 1):
        for p in partitions(n - t, t):
            yield (t,) + p


def positive_det(A):
    """Bareiss on a symmetric input, returning zero if it fails Sylvester."""
    B = [list(row) for row in A]
    last = 1
    for i, r in enumerate(B):
        if r[i] <= 0:
            return 0
        for j in range(i + 1, len(B)):
            x = B[j][i]
            for k in range(i + 1, len(B)):
                B[j][k], rem = divmod(r[i] * B[j][k] - x * r[k], last)
                assert rem == 0
        last = r[i]
    return last


def lower_examples():
    # One center and m leaves at the end of the Gram. The leaves all
    # join the same ordinary clique, and form a clique among themselves.
    for m, p, center, leaf in [
        (1, (4, 4, 4, 3, 3, 3), 3, 4),
        (2, (4, 4, 3, 3, 3, 3), 0, 2),
        (3, (4, 4, 3, 3, 3, 2), 0, 5),
    ]:
        groups = [i for i, t in enumerate(p) for _ in range(t)]
        r = len(groups)
        labels = groups + [center] + [leaf] * m
        A = [
            [23 if i == j else 3 if u == v else -1 for j, v in enumerate(labels)]
            for i, u in enumerate(labels)
        ]
        for t in range(r + 1, 23):
            assert A[r][t] == -1
            A[r][t] = A[t][r] = -5
        assert positive_det(A) == PEAKS[m] * 4**22


class Ordinary:
    def __init__(self, p):
        self.p = p
        self.k = 23 - sum(p)
        self.H = block(23, p) // 4 ** (sum(p) - 1)
        assert self.H * 4 ** (sum(p) - 1) == block(23, p)
        self.L = lcm(*(x + 5 for x in p))
        self.w = tuple(self.L * x // (x + 5) for x in p)
        self.b = 4 * self.L - sum(self.w)
        self.E = self.L * self.b
        assert self.b > 0

    def threshold(self, depth):
        # A determinant which would strictly beat the displayed peak.
        return ceiling((PEAKS[depth] + 1) * self.E**self.k, self.H)

    def diag(self, u):
        return 6 * self.E - u * self.b - (self.L - u) ** 2

    def coarse(self, goal):
        """Upper bounds after forgetting the relative order of equal cliques."""
        z = Counter(self.p)
        sizes = list(z.values())
        vals = [self.L * x // (x + 5) for x in z]
        labels = []
        for g in product(*(range(1 + x) for x in sizes)):
            u = sum(a * t for a, t in zip(vals, g))
            d = self.diag(u)
            if d > 0:
                labels.append((d, self.L - u, g))
        labels.sort(reverse=True)
        s = labels[0][0]
        if s**self.k < goal:
            return 0, 0, 0, 0
        best = [0] * len(labels)
        edges = []
        # Any edge of a successful pattern must pass this Fischer bound.
        cut = ceiling(goal, s ** (self.k - 2))
        for i, (x, mu, g) in enumerate(labels):
            if x * x < cut:
                break
            for j in range(i, len(labels)):
                y, nu, r = labels[j]
                if x * y < cut:
                    break
                lo = sum(a * max(0, c + f - t) for a, c, f, t in zip(vals, g, r, sizes))
                hi = sum(a * min(c, f) for a, c, f in zip(vals, g, r))
                lower, upper = lo * self.b + mu * nu, hi * self.b + mu * nu
                gap = min(max(0, lower - t * self.E, t * self.E - upper) for t in (-1, 2))
                upper = x * y - gap * gap
                if upper < cut:
                    continue
                best[i] = max(best[i], upper)
                best[j] = max(best[j], upper)
                edges.append((i, j, upper))
        # Integer floors are safe since the scaled Schur determinants
        # of every principal submatrix are integers.
        pair = max(best)
        wedge = max(u**2 // x[0] for u, x in zip(best, labels))
        star = max(u**3 // (x[0] ** 2) for u, x in zip(best, labels))
        path = max(
            (u * best[i] * best[j] // (labels[i][0] * labels[j][0]) for i, j, u in edges), default=0
        )
        return pair, wedge, star, path

    def expand(self):
        w = [0]
        for x in self.w:
            w += [v + x for v in w]
        self.sum = w
        self.s = [self.diag(u) for u in w]
        self.mu = [self.L - u for u in w]
        self.ids = sorted((i for i, v in enumerate(self.s) if v > 0), key=lambda i: -self.s[i])

    def cost(self, i, j):
        return self.sum[i & j] * self.b + self.mu[i] * self.mu[j]

    def pairs(self, cut):
        out = []
        for h, i in enumerate(self.ids):
            if self.s[i] ** 2 < cut:
                break
            for j in self.ids[h:]:
                val = self.s[i] * self.s[j]
                if val < cut:
                    break
                c = self.cost(i, j)
                for t in (-1, 2):
                    a = t * self.E - c
                    if val - a * a >= cut:
                        out.append((val - a * a, i, j, a))
        return sorted(out, reverse=True)

    def build(self, ids, edges):
        # edges has actual scaled off-diagonals on fixed pairs. All
        # unspecified entries are binary. Test every relative assignment.
        k = len(ids)
        A = [[0] * k for _ in ids]
        free = []
        for j, m in enumerate(ids):
            A[j][j] = self.s[m]
            for i, l in enumerate(ids[:j]):
                if (i, j) in edges:
                    A[j][i] = A[i][j] = edges[i, j]
                else:
                    free.append((i, j, self.cost(l, m)))
        for b in range(1 << len(free)):
            for h, (i, j, c) in enumerate(free):
                A[j][i] = A[i][j] = self.E * ((b >> h) & 1) - c
            yield positive_det(A)


def stars(B, goal, degree, stats, triangle=False, extra=1):
    """Two or three leaves, optionally with one more disjoint pair."""
    B.expand()
    s = B.s
    g = ceiling(goal, extra)
    neighbors = defaultdict(list)
    for p, i, j, a in B.pairs(ceiling(g, max(s) ** (degree - 1))):
        neighbors[i].append((p, j, a))
        if i != j:
            neighbors[j].append((p, i, a))
    for i, adj in neighbors.items():
        limit = g * s[i] ** (degree - 1)
        best = adj[0][0]
        if best**degree < limit:
            continue
        usable = [u for u in adj if u[0] * best ** (degree - 1) >= limit]
        for f in combinations_with_replacement(usable, degree):
            if f[0][0] * f[1][0] * (f[2][0] if degree == 3 else 1) < limit:
                continue
            if degree == 3:
                ids = [i] + [t[1] for t in f]
                fixed = {(0, j + 1): u[2] for j, u in enumerate(f)}
                for d in B.build(ids, fixed):
                    stats["star4"] += 1
                    assert d < goal
                continue
            (_, j, x), (_, l, y) = f
            c = B.cost(j, l)
            for t in (-1, 2) if triangle else (0, 1):
                z = t * B.E - c
                d = f[0][0] * s[l] - s[i] * z * z - s[j] * y * y + 2 * x * y * z
                stats["triangle" if triangle else "wedge"] += 1
                if d < g:
                    continue
                assert B.k == 5, (B.p, d, goal)
                for v, r, h, z2 in B.pairs(ceiling(goal, d)):
                    fixed = {(0, 1): x, (0, 2): y, (1, 2): z, (3, 4): z2}
                    for w in B.build((i, j, l, r, h), fixed):
                        stats["wedge_pair"] += 1
                        assert w < goal


def four(B, A, C):
    # Expansion by the two diagonal 2x2 blocks, valid even when singular.
    h, i, j, a = A
    t, k, l, d = C
    x, y, z, r = B.s[i], B.s[j], B.s[k], B.s[l]
    ac, ad, bc, bd = (-B.cost(m, n) for m, n in ((i, k), (i, l), (j, k), (j, l)))
    for g, m, o, v in product((ac, B.E + ac), (ad, B.E + ad), (bc, B.E + bc), (bd, B.E + bd)):
        val = (
            h * t
            - r * (y * g * g - 2 * a * g * o + x * o * o)
            - z * (y * m * m - 2 * a * m * v + x * v * v)
            + 2 * d * (y * g * m - a * (g * v + m * o) + x * o * v)
            + (g * v - m * o) ** 2
        )
        yield val, (g, m, o, v)


def matching(B, goal, upper, stats):
    B.expand()
    P = B.pairs(ceiling(goal, upper ** (B.k // 2 - 1)))
    if not P:
        return
    top = P[0][0]
    if top ** (B.k // 2) < goal:
        return
    cut = ceiling(goal, top) if B.k == 6 else goal
    graph = defaultdict(dict)
    for i, A in enumerate(P):
        for j in range(i, len(P)):
            if A[0] * P[j][0] < cut:
                break
            stats["four_in_" + str(B.k)] += 16
            keep = [(u, g) for u, g in four(B, A, P[j]) if u >= cut]
            if not keep:
                continue
            assert B.k == 6
            graph[i][j] = keep
    # Nondecreasing pair indices, with repetition. Fischer on each split
    # into four and two coordinates is sufficient for pruning.
    for i, first in graph.items():
        for j, ij in first.items():
            for h, jh in graph.get(j, {}).items():
                if h not in first:
                    continue
                for (u, g1), (v, g2), (w, g3) in product(ij, jh, first[h]):
                    if min(u * P[h][0], v * P[i][0], w * P[j][0]) < goal:
                        continue
                    ids = []
                    fixed = {}
                    for l in (i, j, h):
                        _, r, t, z = P[l]
                        fixed[len(ids), len(ids) + 1] = z
                        ids.extend((r, t))
                    for x, y, g in ((0, 2, g1), (2, 4, g2), (0, 4, g3)):
                        for m, z in enumerate(g):
                            fixed[x + m // 2, y + m % 2] = z
                    assert len(fixed) == 15
                    stats["six"] += 1
                    assert next(B.build(ids, fixed)) < goal


def check_exceptions():
    lower_examples()
    v = Fraction(19351404648857600000000000000, 4**22)
    U = Fraction(8894085385420800000000000000000, 4**22)
    # All three thresholds permit the strengthened alphabet and cloning.
    L = PEAKS[3]
    assert L > 396 * v > (20 - Fraction(4, 23)) ** 2 * v
    assert 70 * (23 * 21 - 70) ** 20 * 23**2 < L * 4**22 * 20**20
    assert L + Fraction(40, 67) * (L - Fraction(7169, 25) * v) > U
    assert PEAKS[3] < RECORD**2 < PEAKS[2] < PEAKS[1]
    assert list(map(isqrt, PEAKS)) == [0, 692178263, 675457021, 660789359]
    stats = Counter()
    for k in range(2, 7):
        for p in partitions(23 - k):
            B = Ordinary(p)
            stats["partitions"] += 1
            if k <= 4:
                g = B.threshold(1 if k == 2 else 2)
                P, W, S, L = B.coarse(g)
                if k == 2:
                    assert P < g
                if k == 3 and W >= g:
                    stars(B, g, 2, stats)
                if k == 4 and P**2 >= g:
                    matching(B, g, P, stats)
            if k < 3:
                continue
            g = B.threshold(3)
            P, W, S, L = B.coarse(g)
            if k == 3 and W >= g:
                stars(B, g, 2, stats, triangle=True)
            if k == 4:
                assert L < g
                if S >= g:
                    stars(B, g, 3, stats)
            if k == 5 and W * P >= g:
                stars(B, g, 2, stats, extra=P)
            if k == 6 and P**3 >= g:
                matching(B, g, P, stats)
    print(
        "SHARP EXCEPTIONS: maxima by minimum depth",
        PEAKS[1:],
        "exact tests",
        dict(stats),
        flush=True,
    )


if __name__ == "__main__":
    check_exceptions()
