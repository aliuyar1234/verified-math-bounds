"""Classify sign matrices with the order-23 record Gram.

Equivalence means row and column permutations and independent sign changes.
Transposition is tested separately. The global search must still establish
that no other Gram occurs at or above the record.
"""

from collections import Counter
from itertools import permutations, product
from math import factorial
from fractions import Fraction

from signs_r2 import cliques, compress, compressed_inverse, dot, filter_types, gram, multiplicities

PAIR = range(3, 9)
QUADS = (9, 10)
AXES = ((1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1))
SIZES = (1, 1, 1, 2, 2, 2, 2, 2, 2, 4, 4)


def matchings(ids):
    if not ids:
        yield ()
    else:
        for j in ids[1:]:
            for rest in matchings(tuple(i for i in ids[1:] if i != j)):
                yield ((ids[0], j),) + rest


def negative_first(t):
    assert abs(t[0]) == 1
    return tuple(-t[0] * x for x in t)


def pair_index(t):
    assert not t[9] and not t[10]
    hits = [j for j in PAIR if not t[j]]
    assert len(hits) == 1
    return hits[0]


def quad_index(t):
    assert all(not t[j] for j in PAIR)
    hits = [j for j in QUADS if abs(t[j]) == 2]
    assert len(hits) == 1 and abs(t[19 - hits[0]]) == 4
    return hits[0]


def patterns(G, k):
    sizes, H, groups = compress(G)
    assert sizes == SIZES and [i for g in groups for i in g] == list(range(23))
    R = compressed_inverse(sizes, H, k)
    reason, data = filter_types(sizes, H, R, k)
    assert reason == "live"
    types, images, _, _, comp, live = data
    assert len(types) == len(live) == 20
    supports = list(cliques(live, comp))
    sols = list(multiplicities(sizes, data))
    assert len(sols) == len(supports) == 2
    assert all(len(s) == 11 for s in supports)
    assert {tuple(i for i, w in sol) for sol in sols} == set(supports)
    desc = []
    for sol in sols:
        assert Counter(w for i, w in sol) == {1: 3, 2: 6, 4: 2}
        b = tuple(sorted((negative_first(types[i]), w) for i, w in sol))
        assert all(tuple(map(abs, t)) == sizes for t, w in b if w == 1)
        assert sorted(pair_index(t) for t, w in b if w == 2) == list(PAIR)
        assert sorted(quad_index(t) for t, w in b if w == 4) == list(QUADS)
        for i, w in sol:
            assert -dot(images[i], types[i]) == 3 * k * k
        desc.append(b)
    assert len(set(desc)) == 2
    return tuple(sorted(desc)), H, groups


def matrix(pattern, matching, orientations):
    # Axes are indexed by the three matched pairs. The relative signs
    # differ within a pair. Try every choice at the first members.
    axes = {}
    for i, (l, r) in enumerate(matching):
        for j, s in ((l, 1), (r, -1)):
            axes[j, 9] = AXES[i]
            axes[j, 10] = tuple(x * s * orientations[i] for x in AXES[i])
    cols = []
    for t, w in pattern:
        for i in range(w):
            col = []
            for j, h in enumerate(SIZES):
                x = t[j]
                if abs(x) == h:
                    col.extend([x // h] * h)
                elif w == 2:
                    sign = 1 - 2 * i
                    if j in PAIR:
                        assert j == pair_index(t)
                        col.extend((sign, -sign))
                    else:
                        col.extend(sign * y for y in axes[pair_index(t), j])
                elif w == 4:
                    a = quad_index(t)
                    z = t[a] // 2
                    if j in PAIR:
                        y = z * axes[j, a][i]
                        col.extend((y, -y))
                    else:
                        assert j == a
                        col.extend(-z if v == i else z for v in range(4))
                else:
                    raise AssertionError
            assert len(col) == 23 and set(col) <= {-1, 1}
            cols.append(tuple(col))
    return tuple(zip(*cols))


def labelings(A, H):
    """Match classes of the input Gram to the chosen reference ordering."""
    sizes, B, h = compress(A)

    def options(s):
        return permutations(i for i, x in enumerate(sizes) if x == s)

    assert sorted(sizes) == list(SIZES)
    for a in options(1):
        for b in options(2):
            for c in options(4):
                p = a + b + c
                if all(H[i][j] == B[u][v] for i, u in enumerate(p) for j, v in enumerate(p[:i])):
                    yield tuple(i for j in p for i in h[j])


def row_matches(A, B, groups, outer, maps=None):
    # For A and B with the same parity Gram, count actual row
    # permutations carrying A to B up to signed column permutations.
    def masks(A):
        return [sum((x > 0) << i for i, x in enumerate(r)) for r in A]

    X = masks(A)
    Y = masks(B)
    order = [0, 1, 2, 15, 19, 3, 5, 7, 9, 11, 13, 16, 20, 17, 21, 4, 6, 8, 10, 12, 14, 18, 22]
    owner = {x: i for i, g in enumerate(groups) for x in g}
    allmask = (1 << 23) - 1

    def split(cells, row):
        return tuple(v for a in cells for v in (a & row, a & ~row) if v)

    fixed = [(allmask,)]
    for j in order[1:]:
        fixed.append(split(fixed[-1], Y[j] ^ Y[0]))
    assert len(fixed[-1]) == 23
    wanted = [
        tuple((v & (Y[j] ^ Y[0])).bit_count() for v in fixed[k]) for k, j in enumerate(order[1:])
    ]

    correspondence = [None] * 23

    def visit(t, left, cells):
        if t == len(order):
            if maps is not None:
                rows = tuple(correspondence)
                cols = [None] * 23
                for source, target in zip(cells, fixed[-1], strict=True):
                    cols[target.bit_length() - 1] = source.bit_length() - 1
                assert sorted(rows) == sorted(cols) == list(range(23))
                assert all(
                    A[rows[i]][cols[j]] * A[rows[0]][cols[j]] == B[i][j] * B[0][j]
                    for i in range(23)
                    for j in range(23)
                )
                maps.append((rows, tuple(cols)))
            return 1
        g = owner[order[t]]
        out = 0
        for i in options[g]:
            if not (left >> i) & 1:
                continue
            u = X[i] ^ base
            if any((v & u).bit_count() != b for v, b in zip(cells, wanted[t - 1])):
                continue
            correspondence[order[t]] = i
            out += visit(t + 1, left ^ (1 << i), split(cells, u))
        return out

    total = 0
    for p in outer:
        options = [[p[j] for j in g] for g in groups]
        correspondence[0] = p[0]
        base = X[p[0]]
        total += visit(1, allmask ^ (1 << p[0]), (allmask,))
    return total


def classify(X, k):
    G = gram(X)
    desc, H, groups = patterns(G, k)
    outer = tuple(labelings(G, H))
    assert len(outer) == 12
    assert {tuple(t * x for x in a) for a in AXES for t in (1, -1)} == {
        v for v in product((-1, 1), repeat=4) if sum(v) == 0
    }
    # Independent permutations of the two sets of four rows realize
    # every permutation of the three axes, up to their signs.
    assert (
        len(
            {tuple(negative_first([a[i] for i in p]) for a in AXES) for p in permutations(range(4))}
        )
        == 6
    )
    reps = []

    def find_class(A):
        return next((i for i, B in enumerate(reps) if row_matches(A, B, groups, outer)), None)

    candidates = 0
    for b in desc:
        for M in matchings(tuple(PAIR)):
            for signs in product((-1, 1), repeat=3):
                Y = matrix(b, M, signs)
                assert gram(Y) == G
                if find_class(Y) is None:
                    reps.append(Y)
                candidates += 1
    assert candidates == 240 and len(reps) == 14
    assert find_class(X) is not None
    auto = []
    dual = []
    for i, Y in enumerate(reps):
        # The same row matching count, doubled for the common row sign.
        auto.append(2 * row_matches(Y, Y, groups, outer))
        rows = [tuple(x * (-1) ** c.count(-1) for x in c) for c in zip(*Y)]
        p = next(labelings(gram(rows), H))
        Z = [rows[j] for j in p]
        assert gram(Z) == G
        j = find_class(Z)
        assert j is not None
        dual.append(j)
    assert Counter(auto) == {16: 8, 48: 6}
    assert all(dual[j] == i for i, j in enumerate(dual))
    assert sum(i == j for i, j in enumerate(dual)) == 6
    mass = sum(Fraction(1, n) for n in auto)
    assert mass == Fraction(5, 8)
    labelled = 2 * factorial(23) ** 2 * mass
    assert labelled.denominator == 1
    print(
        "CLASSIFICATION: record Gram, representatives before equivalence",
        candidates,
        "classes",
        len(reps),
        "up to transposition",
        sum(i <= j for i, j in enumerate(dual)),
    )
    print("SIGNED STABILIZERS", auto, "transpose indices (1-based)", [x + 1 for x in dual])
    print("BINARY LABELLED COUNT from this Gram", labelled)
    return [(Y, auto[i], dual[i] + 1) for i, Y in enumerate(reps)]


def catalogue(classes):
    rows = [
        "Order 23. One representative per signed row and column equivalence class of the record Gram.",
        "The stabilizer counts ordered pairs of signed permutations, including the common sign change.",
    ]
    for i, (Y, o, t) in enumerate(classes, 1):
        rows.extend(("", f"Class {i}    stabilizer {o}    transpose class {t}"))
        rows.extend("".join("+" if x == 1 else "-" for x in row) for row in Y)
    return "\n".join(rows) + "\n"


def binary_orbits(classes):
    """Distinguish a row and a column before normalizing and deleting them."""
    G = gram(classes[0][0])
    _, H, groups = compress(G)
    outer = tuple(labelings(G, H))
    indices = range(23)
    anchors = set(product(indices, repeat=2))
    fixed = 0
    histogram = Counter()
    counts = []
    for number, (Y, order, transpose_index) in enumerate(classes, 1):
        maps = []
        assert 2 * row_matches(Y, Y, groups, outer, maps) == order
        assert len(set(maps)) == len(maps)
        dual = []
        if transpose_index == number:
            rows = [tuple(x * (-1) ** c.count(-1) for x in c) for c in zip(*Y)]
            p = next(labelings(gram(rows), H))
            Z = [rows[j] for j in p]
            assert 2 * row_matches(Z, Y, groups, outer, dual) == order
        left = anchors.copy()
        count = 0
        while left:
            i, j = min(left)
            orbit = {(a[i], b[j]) for a, b in maps}
            assert (i, j) in orbit and orbit <= left
            left -= orbit
            stabilizer = sum(a[i] == i and b[j] == j for a, b in maps)
            assert len(orbit) * stabilizer == len(maps)
            histogram[stabilizer] += 1
            if dual:
                reverse = {(b[j], p[a[i]]) for a, b in dual}
                assert len(reverse) == len(orbit) and (reverse == orbit or not (reverse & orbit))
                fixed += reverse == orbit
            count += 1
        counts.append(count)
    assert all(counts[t - 1] == q for q, (_, _, t) in zip(counts, classes))
    mass = sum(Fraction(v, k) for k, v in histogram.items())
    assert mass * factorial(22) ** 2 == Fraction(5, 4) * factorial(23) ** 2
    assert counts == [43 if order == 48 else 125 for X, order, dual in classes]
    assert histogram == {1: 376, 2: 300, 3: 12, 4: 480, 8: 90}
    assert (sum(counts), fixed, (sum(counts) + fixed) // 2) == (1258, 90, 674)
    print(
        "BINARY ORBITS",
        counts,
        "total",
        sum(counts),
        "self-transpose",
        fixed,
        "with transposition",
        (sum(counts) + fixed) // 2,
        "stabilizers",
        dict(sorted(histogram.items())),
    )
    return counts, fixed, histogram


def geometry(classes, k):
    """Cofactor distribution, cube symmetries and Euclidean simplex classes."""
    G = gram(classes[0][0])
    sizes, H, groups = compress(G)
    outer = tuple(labelings(G, H))
    R = compressed_inverse(sizes, H, k)
    label = {a: i for i, g in enumerate(groups) for a in g}
    cells = range(23)
    spectrum = None
    cubes = Counter()
    shapes = {}
    geometric_counts = Counter()
    for X, aut, _ in classes:
        # P = 2k X^{-T}. Check the complete inverse identity independently.
        w = [[(i == j) * k**2 + R[label[i]][label[j]] for j in cells] for i in cells]
        P = [[sum(x * a for x, a in zip(row, col)) // (10 * k) for col in zip(*X)] for row in w]
        assert all(
            sum(a * b for a, b in zip(row, v)) == 2 * k * (i == j)
            for i, row in enumerate(P)
            for j, v in enumerate(X)
        )
        hist = Counter(X[i][j] * P[i][j] for i in cells for j in cells)
        assert len(hist) == 28 and min(hist) == 16593750 and max(hist) == 113578125
        assert hist[min(hist)] == 12 and hist[max(hist)] == 3
        assert spectrum is None or hist == spectrum
        spectrum = hist

        maps = []
        assert 2 * row_matches(X, X, groups, outer, maps) == aut
        left = set(cells)
        while left:
            j = min(left)
            orbit = {b[j] for a, b in maps}
            assert j in orbit and orbit <= left
            left -= orbit
            stab = sum(b[j] == j for a, b in maps)
            assert len(orbit) * stab == len(maps)
            cubes[stab] += 1
            shape = min(
                negative_first(tuple(sum(X[p[i]][j] for i in g) for g in groups)) for p in outer
            )
            bary = tuple(sorted(X[i][j] * P[i][j] for i in cells))
            assert sum(bary) == 2 * k and min(bary) > 0
            assert shape not in shapes or shapes[shape] == bary
            shapes[shape] = bary
            geometric_counts[shape] += 1
    mass = sum(Fraction(v, t) for t, v in cubes.items())
    assert mass * 2**22 * factorial(22) == 5 * 2**20 * factorial(23)
    assert cubes == {1: 8, 3: 6, 4: 60, 8: 30} and sum(cubes.values()) == 104
    assert len(shapes) == len(set(shapes.values())) == 4
    assert sorted(geometric_counts.values()) == [14, 30, 30, 30]
    print("SINGLE FLIPS", sorted(spectrum.items()))
    print(
        "CUBE SIMPLICES",
        sum(cubes.values()),
        "stabilizers",
        dict(sorted(cubes.items())),
        "Euclidean classes",
        len(shapes),
        "counts",
        sorted(geometric_counts.values()),
        "barycentric multisets",
        len(set(shapes.values())),
    )


if __name__ == "__main__":
    from verify_r2 import WITNESSES, RECORD, det
    from pathlib import Path

    X = [[1 if t == "+" else -1 for t in r] for r in WITNESSES[23].splitlines()]
    X = [[v * (-1) ** r.count(-1) for v in r] for r in X]
    assert abs(det(X)) == RECORD * 2**22
    classes = classify(X, RECORD)
    binary_orbits(classes)
    geometry(classes, RECORD)
    assert all(abs(det(Y)) == RECORD * 2**22 for Y, o, t in classes)
    assert (Path(__file__).parent / "designs_r2.txt").read_text() == catalogue(classes)
