"""Reconstruct a de Grey--Haugstrup attachment graph. No floating point."""

from fractions import Fraction as F
from math import isqrt
from itertools import combinations
from pathlib import Path
import json


def test(b):
    if not b:
        raise ValueError("graph verification failed")


# Short exact interval calculation, solely for signs and distinctness.
class I:
    def __init__(self, a, b=None):
        self.a = F(a)
        self.b = F(b) if b is not None else self.a

    def __add__(self, v):
        v = box(v)
        return I(self.a + v.a, self.b + v.b)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.b, -self.a)

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return v + (-self)

    def __mul__(self, v):
        v = box(v)
        p = [s * t for s in (self.a, self.b) for t in (v.a, v.b)]
        return I(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, v):
        v = box(v)
        test(v.a > 0)
        return self * I(1 / v.b, 1 / v.a)

    def __rtruediv__(self, v):
        return box(v) / self


def box(v):
    return v if isinstance(v, I) else I(v)


def sqrt(v):
    v = box(v)
    test(v.a > 0)
    q = 10**22
    return I(F(isqrt(int(v.a * q * q)), q), F(1 + isqrt(int(v.b * q * q)), q))


def dot(p, q):
    return sum(x * y for x, y in zip(p, q))


def sub(p, q):
    return [x - y for x, y in zip(p, q)]


def norm(p):
    return dot(p, p)


def mul(t, p):
    return [t * x for x in p]


def cross(x, y):
    return [x[i - 2] * y[i - 1] - x[i - 1] * y[i - 2] for i in range(3)]


# Entries are numerators over 48 in the basis (1,sqrt(2),sqrt(23),sqrt(46)).
def vec(x, y, z):
    return [(x, 0, 0, 0), y, z]


def scalar(x):
    return (x, 0, 0, 0)


def local():
    P = [vec(80, scalar(0), scalar(0))]
    for x in [64, 16]:
        for s in [1, -1]:
            P.append(vec(x, (0, 0, 8, 0), scalar(s * 24)))
    for t in [1, -1]:
        for s in [1, -1]:
            P.append(vec(40, (0, -9 * t, 2, 0), (6 * s, 0, 0, 3 * s * t)))
    return P


def unit(u, v):
    a = b = c = d = 0
    for p, q in zip(u, v):
        e, f, g, h = sub(p, q)
        a += e * e + 2 * f * f + 23 * g * g + 46 * h * h
        b += 2 * e * f + 46 * g * h
        c += 2 * e * g + 4 * f * h
        d += 2 * e * h + 2 * f * g
    return (a, b, c, d) == (48**2, 0, 0, 0)


def embed(base, P, i, j, k):
    # A,B,C global anchors. C is origin in the local orthonormal chart.
    A = sub(base[i], base[k])
    B = sub(base[j], base[k])
    a = F(norm(A), 162)
    b = F(norm(B), 162)
    ab = F(dot(A, B), 162)
    h = (a + F(5, 3)) / 2
    ell = F(29, 12)
    u = F(4, 3)
    v = sqrt(23) / 6
    # Circle-line intersection: ax^2+ay^2=a, u*ax+v*ay=h.
    det = sqrt(ell * a - h * h)
    ax = (u * h - v * det) / ell
    ay = (v * h + u * det) / ell
    bx = (b + F(16, 9)) * F(3, 10)
    by = (ab - ax * bx) / ay
    bz = sqrt(b - bx * bx - by * by)
    # Map (ax,ay,0), (bx,by,bz) back to A,B using matching Gram matrices.
    U = mul(1 / sqrt(162), A)
    V = mul(1 / sqrt(162), B)
    W = cross(U, V)
    det = a * b - ab * ab
    test(det > 0)
    roots = [1, sqrt(2), sqrt(23), sqrt(46)]
    coords = []
    for p in P:
        x, y, z = [dot(r, roots) / 48 for r in p]
        va = x * ax + y * ay
        vb = x * bx + y * by + z * bz
        vw = x * ay * bz - y * ax * bz + z * (ax * by - ay * bx)
        coords.append(
            [
                base[k][d] / sqrt(162)
                + ((b * va - ab * vb) * U[d] + (a * vb - ab * va) * V[d] + vw * W[d])
                / det
                for d in range(3)
            ]
        )
    return coords


def graph():
    base = [
        [15, 0, 0],
        [0, 15, 0],
        [0, 0, 15],
        [4, 4, -5],
        [4, -5, 4],
        [-5, 4, 4],
        [12, 12, 3],
        [12, 3, 12],
        [3, 12, 12],
        [3, 3, 3],
        [7, 7, 7],
    ]
    P = local()
    verts = [mul(1 / sqrt(162), r) for r in base]
    E = [
        (i, j)
        for i, j in combinations(range(11), 2)
        if norm(sub(base[i], base[j])) == 162
    ]
    for i, j, k in [(0, 1, 2), (6, 2, 3), (8, 0, 5), (7, 1, 4)]:
        m = len(verts)
        verts.extend(embed(base, P, i, j, k))
        E.extend(
            (m + r, m + s) for r, s in combinations(range(9), 2) if unit(P[r], P[s])
        )
        E.extend([(j, m), (i, m + 1), (i, m + 2)])
        for r in range(3, 9):
            test(unit(P[r], [scalar(0)] * 3))
            E.append((k, m + r))
    for p, q in combinations(verts, 2):
        test(any(x.b < y.a or y.b < x.a for x, y in zip(p, q)))
    test(len(verts) == 47 and len(E) == len(set(E)) == 146)
    return E


def color(E, k, n=47, triples=()):
    adj = [set() for _ in range(47)]
    cols = [-1] * 47
    nodes = 0
    for a, b in E:
        adj[a].add(b)
        adj[b].add(a)

    def go(t, nused):
        nonlocal nodes
        nodes += 1
        if any(cols[a] >= 0 and cols[a] == cols[b] == cols[c] for a, b, c in triples):
            return False
        if t == n:
            return True
        best = None
        for v in range(n):
            if cols[v] >= 0:
                continue
            bad = {cols[z] for z in adj[v]} - {-1}
            if len(bad) == k:
                return False
            if best is None or (len(bad), len(adj[v])) > best:
                best = (len(bad), len(adj[v]))
                i = v
                used = bad
        for c in range(min(nused + 1, k)):
            if c in used:
                continue
            cols[i] = c
            if go(t + 1, max(nused, c + 1)):
                return True
            cols[i] = -1
        return False

    ans = go(0, 0)
    if ans:
        test(all(cols[a] != cols[b] for a, b in E))
    return ans, nodes


def check_graph():
    E = graph()
    # All nine vertices in an attachment lose a color if its anchors agree.
    triples = []
    h = 0
    for m in range(11, 47, 9):
        inner = [(a - m, b - m) for a, b in E if m <= a < b < m + 9]
        fail, cnt = color(inner, 4, 9)
        test(not fail)
        h += cnt
        external = [(a, b) for a, b in E if a < 11 and m <= b < m + 9]
        test(len(set(b for a, b in external)) == 9)
        triple = tuple(sorted(set(a for a, b in external)))
        test(len(triple) == 3)
        triples.append(triple)
    u, s = color([(a, b) for a, b in E if b < 11], 5, 11, triples)
    v, t = color(E, 6)
    test(not u and v)
    print(
        f"47 vertices, 146 exact unit edges, chi=6. Nodes for gadget checks, 5-color scaffold and 6-color witness: {h}, {s}, {t}."
    )


def gold_norm(v):
    # Return the two integer coefficients of the squared norm in Z[phi].
    a, b = 0, 0
    for x, y in zip(v[::2], v[1::2]):
        a += x * x + y * y
        b += (2 * x + y) * y
    return a, b


def check_gold():
    from itertools import product

    # Trace 16 bounds 2 x^2 + 2xy + 3 y^2 for each coordinate.
    single = [
        (x, y)
        for x, y in product(range(-4, 5), repeat=2)
        if 2 * x * x + 2 * x * y + 3 * y * y <= 16
    ]
    H = {
        x + y + z
        for x, y, z in product(single, repeat=3)
        if gold_norm(x + y + z) == (8, 0)
    }
    test(len(H) == 108)
    S = H | {tuple(i + j for i, j in zip(x, y)) for x in H for y in H}
    colors = json.loads(Path(__file__).with_name("golden_colors.json").read_text())
    test(type(colors) is list and len(colors)==4)
    colors.append(json.loads(Path(__file__).with_name("golden_six.json").read_text()))
    for cutoff, nn, ne, options in [
        (16, 379, 3342, [(5, 0, 0)]),
        (18, 571, 5286, [(6, 1, 0)]),
        (20, 583, 5478, [(6, 2, 5), (7, 3, 0), (6, 4, 0)]),
    ]:
        pts = sorted(p for p in S if dot(gold_norm(p), (2, 1)) <= cutoff)
        E = [
            (i, j)
            for i, j in combinations(range(len(pts)), 2)
            if tuple(sub(pts[i], pts[j])) in H
        ]
        test(len(pts) == nn and len(E) == ne)
        for k, m, err in options:
            test(type(colors[m]) is str and set(colors[m])<=set("0123456789"[:k]))
            v = list(map(int, colors[m]))
            test(len(v) == nn and max(v) < k and sum(v[i] == v[j] for i, j in E) == err)
            print(
                f"Golden module: {len(pts)} vertices, {len(E)} edges, {k} labels, {err} monochromatic edges."
            )


if __name__ == "__main__":
    check_graph()
    check_gold()
