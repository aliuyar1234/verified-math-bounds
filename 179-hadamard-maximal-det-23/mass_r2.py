"""Independent counts for the order-23 design classification.

The input consists of actual sign matrices and the individual column list.
This file imports no other research module.
"""

from collections import Counter
from fractions import Fraction
from math import factorial, prod


def dot(x, y):
    return sum(map(int.__mul__, x, y))


def normalized(X):
    """The unique sign normalization with all row and column products +1."""
    r = list(map(prod, X))
    c = list(map(prod, zip(*X)))
    t = prod(r)
    Y = tuple(tuple(a * b * t * v for b, v in zip(c, row)) for a, row in zip(r, X))
    assert all(prod(y) == 1 for y in Y) and all(prod(y) == 1 for y in zip(*Y))
    return Y


def graph(X):
    # Left and right vertices are distinguished. The cross edges encode
    # positive entries of the normalized matrix. Within each side connect
    # two vertices of inner product 3 to speed up comparisons.
    X = normalized(X)
    Y = tuple(zip(*X))
    vertices = X + Y
    neighbors = []
    for i, x in enumerate(vertices):
        same, other = (X, 23) if i < 23 else (Y, 0)
        d = tuple(dot(x, y) for y in same)
        assert set(d) <= {-1, 3, 23} and d.count(23) == 1
        b = sum((v > 0) << (other + j) for j, v in enumerate(x))
        b |= sum((v == 3) << (23 - other + j) for j, v in enumerate(d))
        neighbors.append(b)
    assert all(
        ((v >> j) & 1) == ((w >> i) & 1)
        for i, v in enumerate(neighbors)
        for j, w in enumerate(neighbors)
    )
    return neighbors


def matches(A, B, initial=None):
    """Enumerate all color-preserving isomorphisms by individualization."""
    n = len(A)
    assert n == len(B)

    def split(cells):
        while True:
            new = []
            for a, b in cells:
                bins = {}
                for s, edges, j in ((a, A, 0), (b, B, 1)):
                    while s:
                        v = s & -s
                        s -= v
                        edge = edges[v.bit_length() - 1]
                        key = tuple((edge & c[j]).bit_count() for c in cells)
                        bins.setdefault(key, [0, 0])[j] |= v
                for x, y in bins.values():
                    if x.bit_count() != y.bit_count():
                        return 0
                    new.append((x, y))
            if len(new) == len(cells):
                break
            cells = new
        if len(cells) == n:
            # The singleton signatures compared every ordered adjacency.
            return 1
        i = min(
            (i for i, (x, y) in enumerate(cells) if x & (x - 1)),
            key=lambda i: cells[i][0].bit_count(),
        )
        a, b = cells[i]
        u = a & -a
        z = b
        count = 0
        while z:
            v = z & -z
            z -= v
            count += split(cells[:i] + [(u, v), (a - u, b - v)] + cells[i + 1 :])
        return count

    if initial is None:
        assert n == 46
        left = (1 << 23) - 1
        initial = (left, left << 23)
    assert sum(initial) == (1 << n) - 1 and sum(b.bit_count() for b in initial) == n
    return split([(x, x) for x in initial])


def inverse(A):
    n = len(A)
    r = [
        [Fraction(x) for x in row] + [Fraction(i == j) for j in range(n)] for i, row in enumerate(A)
    ]
    for i in range(n):
        pivot = r[i][i]
        assert pivot > 0
        r[i] = [x / pivot for x in r[i]]
        for j in range(n):
            if j != i:
                r[j] = [x - r[j][i] * y for x, y in zip(r[j], r[i])]
    return [row[n:] for row in r]


def type_check(A, masks):
    blocks = {}
    for i, r in enumerate(A):
        blocks.setdefault(tuple(x - 20 * (i == j) for j, x in enumerate(r)), []).append(i)
    groups = list(blocks.values())
    sizes = tuple(map(len, groups))
    assert sizes == (1, 1, 1, 2, 2, 2, 2, 2, 2, 4, 4)
    V = {}
    for mask in masks:
        v = tuple(1 - 2 * (mask >> i & 1) for i in range(23))
        assert v[0] == 1
        t = tuple(sum(v[i] for i in g) for g in groups)
        V.setdefault(t, []).append(v)
    assert len(V) == 20
    # The complete graph on types is computed from all compatible
    # individual columns against one representative of each type.
    inv = inverse(A)
    k = 662671875
    K = [[int(4 * k * k * x) for x in row] for row in inv]
    assert all(
        dot(row, v) == 4 * k * k * (i == j) for i, row in enumerate(K) for j, v in enumerate(A)
    )
    nbr = {}
    cap = {}
    for t, cols in V.items():
        w = [dot(r, cols[0]) for r in K]
        assert dot(w, cols[0]) == 4 * k * k and all(x % (2 * k) == 0 for x in w)
        nbr[t] = {u for u, choices in V.items() if u != t and any(dot(w, y) == 0 for y in choices)}
        cap[t] = 20 / (sum(Fraction(x * x, s) for x, s in zip(t, sizes)) - 3)
        assert cap[t] in (1, 2, 4) and len(cols) == {1: 1, 2: 72, 4: 256}[cap[t]]
    common = {t for t in V if len(nbr[t]) == 19}
    assert len(common) == 2 and all(cap[t] == 4 for t in common)
    sides = {frozenset({t} | nbr[t]) for t in V if t not in common}
    assert len(sides) == 2
    P, Q = sides
    assert P & Q == common and P | Q == set(V)
    assert all(nbr[t] == set().union(*(s for s in sides if t in s)) - {t} for t in V)
    for s in sides:
        assert Counter(cap[t] for t in s) == {1: 3, 2: 6, 4: 2}
        assert sum(cap[t] for t in s) == 23
        assert {tuple(i for i, x in enumerate(t) if not x) for t in s if cap[t] == 2} == {
            (i, 9, 10) for i in range(3, 9)
        }
        assert all(tuple(map(abs, t)) == sizes for t in s if cap[t] == 1)
    assert {tuple(map(abs, t)) for t in common} == {
        (1, 1, 1, 0, 0, 0, 0, 0, 0, 2, 4),
        (1, 1, 1, 0, 0, 0, 0, 0, 0, 4, 2),
    }
    print("RAW TYPE GRAPH: two cliques of 11 sharing two vertices, capacity 23 each")


def mass_check(designs):
    graphs = [graph(X) for X in designs]
    assert len(graphs) == 14
    group = []
    for i, G in enumerate(graphs):
        assert all(matches(G, H) == 0 for H in graphs[:i])
        group.append(matches(G, G))
    assert Counter(group) == {8: 8, 24: 6}
    # Color the quotient by class sizes. A within-class permutation
    # is free after its class image has been chosen.
    X = designs[0]
    classes = {}
    for i, x in enumerate(X):
        data = tuple(dot(x, y) - 20 * (i == j) for j, y in enumerate(X))
        classes.setdefault(data, []).append(i)
    sizes = tuple(map(len, classes.values()))
    colors = [sum((s == m) << i for i, s in enumerate(sizes)) for m in set(sizes)]
    R = [sum((row[g[0]] == 3) << i for i, g in enumerate(classes.values())) for row in classes]
    order = matches(R, R, colors) * prod(factorial(s) for s in sizes)
    assert order == 12 * 2**6 * factorial(4) ** 2
    mass = sum(Fraction(order, s) for s in group)
    expected = 2 * 15 * factorial(3) ** 2 * 2**6 * 2**3
    assert mass == expected == 552960
    print(
        "INDEPENDENT SIGN CLASSIFICATION: 14 classes, effective orders",
        group,
        "fixed-Gram mass",
        mass,
    )
