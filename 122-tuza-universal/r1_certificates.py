"""Exact LP identities and independent tests of the private-spine deletion lemma."""

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from random import Random

from r1_stress import geometry, structured


def ids(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def optimum_packings(family, all_ties=True, weights=None):
    if weights is None:
        weights = [1] * len(family)
    conflict = [sum(1 << j for j, s in enumerate(family) if t & s) for t in family]

    @cache
    def best(mask):
        if not mask:
            return 0
        i = (mask & -mask).bit_length() - 1
        return max(best(mask ^ (1 << i)), weights[i] + best(mask & ~conflict[i]))

    def build(mask):
        if not mask:
            yield ()
            return
        i = (mask & -mask).bit_length() - 1
        inc = mask & ~conflict[i]
        if weights[i] + best(inc) == best(mask):
            for tail in build(inc):
                yield (family[i],) + tail
            if not all_ties:
                return
        rest = mask ^ (1 << i)
        if best(rest) == best(mask):
            yield from build(rest)

    yield from build((1 << len(family)) - 1)


def union(masks):
    result = 0
    for m in masks:
        result |= m
    return result


def masks(n):
    return [sum(1 << e for e in t) for t in geometry(n)[1]]


def test_residual(fam, red, counts, all_ties=True):
    # The caller supplies *all* triangles of a graph, each with one red edge.
    with_red = Counter(t & red for t in fam)
    assert all(r.bit_count() == 1 for r in with_red)
    for q in optimum_packings(fam, all_ties):
        counts["packings"] += 1
        flat = union(q)
        free = []
        private = 0
        for t in q:
            if with_red[t & red] != 1:
                continue
            private |= t & red
            choices = tuple(
                1 << e
                for e in ids(t & ~red)
                if all((s & flat) != (1 << e) for s in fam)
            )
            assert choices, (fam, red, q, t)
            free.append(choices)
        if not all_ties:
            free = [x[:1] for x in free]
        for chosen in product(*free):
            counts["side_choices"] += 1
            if chosen:
                counts["nonempty_choices"] += 1
            d = [0] * len(chosen)
            index = {x: i for i, x in enumerate(chosen)}
            candidate = union(chosen)
            for s in fam:
                pair = s & candidate
                if pair.bit_count() == 2:
                    i, j = [index[1 << e] for e in ids(pair)]
                    d[i] |= 1 << j
                    d[j] |= 1 << i
            assert all(not (d[i] & d[j]) for i in range(len(d)) for j in ids(d[i]))
            if any(d):
                counts["nonempty_conflict_graphs"] += 1
            removal = 0
            k = 0
            for a in range(1 << len(d)):
                if a.bit_count() > k and all(not (a & d[i]) for i in ids(a)):
                    removal = union(chosen[i] for i in ids(a))
                    k = a.bit_count()
            cover = flat & ~(private | removal)
            assert all(t & cover for t in fam)
            assert cover.bit_count() == 3 * len(q) - len(chosen) - k
            assert 2 * len(chosen) <= k * (k + 3)


def colorings(family):
    # Branch on the unique red edge of each triangle, keeping compatible choices.
    def visit(i, red, blue):
        if i == len(family):
            yield red
            return
        t = family[i]
        for e in ids(t):
            r = 1 << e
            b = t ^ r
            if not (blue & r or red & b):
                yield from visit(i + 1, red | r, blue | b)

    yield from visit(0, 0, 0)


def census_residual(n):
    triangles = masks(n)
    supports = {
        tuple(t for t in triangles if t & g == t)
        for g in range(1 << len(geometry(n)[0]))
    }
    counts = Counter()
    for fam in sorted(supports):
        for red in colorings(fam):
            counts["families"] += 1
            test_residual(fam, red, counts)
    return dict(sorted(counts.items()))


def opposite(t, other, all_edges):
    common = t & other
    assert common.bit_count() == 1
    # The tips are the vertices appearing in just one of the two faces.
    first = set().union(*(all_edges[i] for i in ids(t)))
    second = set().union(*(all_edges[i] for i in ids(other)))
    return 1 << all_edges.index(tuple(sorted(first ^ second)))


def rotate_books(graph, triangles, singles, doubles, edges, third_support=0):
    """Build the three actual covers in the simultaneous rotation lemma."""
    spines = [front & back for front, back in doubles]
    opp = [opposite(front, back, edges) & graph for front, back in doubles]
    support = [front | back for front, back in doubles]
    initial = union(singles) | union(spines)
    owners = {}
    for j, f in enumerate(opp):
        if f and not (f & initial):
            owners.setdefault(f, j)
    representative = set(owners.values())
    outside = {
        f: j for f, j in owners.items() if not (f & (union(support) | third_support))
    }
    successor = {}
    incoming = {j: [] for j in range(len(doubles))}
    for f, i in owners.items():
        parents = [j for j, book in enumerate(support) if f & book]
        if parents:
            assert len(parents) == 1 and parents[0] != i
            successor[i] = parents[0]
            incoming[parents[0]].append(i)
    adjacency = [set() for _ in doubles]

    def different(i, j):
        adjacency[i].add(j)
        adjacency[j].add(i)

    for i, j in successor.items():
        different(i, j)
    for children in incoming.values():
        for i, j in combinations(children, 2):
            ends_i = edges[opp[i].bit_length() - 1]
            ends_j = edges[opp[j].bit_length() - 1]
            if not (set(ends_i) & set(ends_j)):
                different(i, j)
    colors = {}

    def assign():
        if len(colors) == len(doubles):
            return True
        i = max(
            (j for j in range(len(doubles)) if j not in colors),
            key=lambda j: (
                len({colors[k] for k in adjacency[j] if k in colors}),
                len(adjacency[j]),
            ),
        )
        for c in range(3):
            if all(colors.get(k) != c for k in adjacency[i]):
                colors[i] = c
                if assign():
                    return True
                del colors[i]
        return False

    assert assign()
    base = initial | union(opp)
    assert all(t & base for t in triangles)
    best = 0
    for c in range(3):
        changed = {i for i in representative if colors[i] == c}
        cover = union(singles)
        for j, (front, back) in enumerate(doubles):
            if j not in changed:
                cover |= spines[j] | opp[j]
                continue
            paid = union(opp[i] for i in incoming[j])
            spokes = list(ids((front | back) ^ spines[j]))
            pairs = [
                (1 << x) | (1 << y)
                for x, y in combinations(spokes, 2)
                if set(edges[x]).isdisjoint(edges[y])
            ]
            assert len(pairs) == 2
            cover |= max(pairs, key=lambda pair: (pair & paid).bit_count())
        assert all(t & cover for t in triangles), (
            doubles,
            opp,
            changed,
            triangles,
            cover,
        )
        best = max(best, base.bit_count() - cover.bit_count())
    defects = len(doubles) - len(owners)
    internal = sum(i in successor for i in representative)
    assert 6 * best >= internal - 6 * defects
    return outside, owners, best, defects


def check_pruning(n, graph, tris, old, A, pp, q, counts, exhaustive, orig, free_top):
    edges = geometry(n)[0]
    ae = union(A)
    top_support = union(free_top.values())
    single = [t for t in tris if (t & orig).bit_count() == 1 and not t & top_support]
    bp = [t for t in pp if (t & old).bit_count() == 2]
    reds = union(bp) & ~old
    paired = union(q) & ~old
    w = union(t & old for t in bp if not (t & paired))
    outside = [t for t in tris if not t & ae]
    obligations = {}
    for page in A:
        if page & top_support:
            continue
        legs = [1 << i for i in ids(page & ~orig)]
        for e in legs:
            obligations[e] = [t & old for t in single if t & ae == e]
        a, b = [len(obligations[e]) for e in legs]
        assert not a or not b or a == b == 1
    cuts = (
        range(1 << (n - 1))
        if exhaustive
        else (0, (1 << n) // 3, (1 << n) // 5, (1 << n) // 7)
    )
    saved = 0
    costs = 0
    roots = 0
    for back in q:
        front = next(t for t in bp if t & back & ~old)
        opp = opposite(front, back, edges)
        roots += bool(opp & graph and not opp & (old | reds))
    for bit in cuts:
        cross = sum(
            1 << i for i, (u, v) in enumerate(edges) if ((bit >> u) ^ (bit >> v)) & 1
        )
        chosen = (ae & ~top_support) | (top_support & ~cross) | w | (old & ~cross)
        for t in outside:
            if not (chosen & t):
                assert (t & ~old).bit_count() == 1
                chosen |= t & ~old
        drop = union(
            e
            for e, required in obligations.items()
            if e & cross and all(not (edge & cross) for edge in required)
        )
        assert not (drop & reds)
        assert all(t & (chosen & ~drop) for t in tris)
        costs += (chosen & ~drop).bit_count()
        saved += drop.bit_count()
        counts["cut_covers"] += 1
    if exhaustive:
        assert 2 * saved >= (len(A) - len(free_top)) * len(cuts)
        assert 4 * costs <= len(cuts) * (
            2 * orig.bit_count()
            + 8 * len(A)
            + 6 * len(bp)
            - 4 * len(q)
            + roots
            - 2 * len(free_top)
        )


def inspect_books(n, graph, tris, p, A, pp, q, counts, thorough, free_top):
    edges = geometry(n)[0]
    orig = union(p)
    old = orig & ~union(free_top.values())
    ae = union(A)
    be = old & union(pp)
    qold = old & union(q)
    tail = [t for t in tris if not t & (ae | be | qold)]
    deeper = next(optimum_packings(tail, False))

    def spine(t):
        return t & ~old

    packed_red = union(pp) & ~old
    by_red = {spine(t): t for t in pp if spine(t)}
    second = {spine(t): t for t in q}
    third = {spine(t): t for t in deeper}
    residual = [t for t in tris if not t & (ae | be)]
    private = [t for t in q if sum(bool(u & spine(t)) for u in residual) == 1]
    roots = {}
    root_spines = set()
    root_count = 0
    for red, t in second.items():
        opp = opposite(by_red[red], t, edges)
        if opp & graph and not opp & (packed_red | old):
            root_count += 1
            root_spines.add(red)
            roots.setdefault(opp, red)
    helpers = {
        red
        for red, t in second.items()
        if opposite(by_red[red], t, edges) in root_spines
    }
    assert helpers <= {spine(t) for t in private}
    counts["helpers"] += len(helpers)
    rotation = {red: opp for opp, red in roots.items()}
    active = set(second)
    # "Ordinary" books below are all original single pages.
    ordinary = [*A, *(t for t in pp if spine(t) not in active)]
    core = union(ordinary)
    refined = (
        core
        | union(second)
        | union(graph & opposite(by_red[spine(t)], t, edges) for t in private)
    )
    assert all(t & refined for t in tris)
    ordinary_cover = (
        core
        | union(second)
        | union(
            graph & opposite(by_red[red], t, edges)
            for red, t in second.items()
            if red not in third
        )
    )
    assert all(t & ordinary_cover for t in tris)
    assert ordinary_cover.bit_count() <= 3 * (len(A) + len(pp)) - len(q) - len(
        deeper
    ) - root_count + len(roots) - len(helpers)
    assert refined.bit_count() <= 3 * (len(A) + len(pp)) - 2 * len(q) + len(
        private
    ) - root_count + len(roots) - len(helpers)
    frames = [(by_red[e], second[e]) for e in second]
    outside, representatives, gain, defects = rotate_books(
        graph, tris, ordinary, frames, edges, union(deeper) & old
    )
    v = sum(bool(f & old) for f in representatives)
    free_blue = {f: j for f, j in outside.items() if f & old}
    assert v + len(helpers) <= len(private) - root_count
    assert 6 * gain >= v - len(free_blue) - 2 * len(deeper) - 6 * defects
    counts["middle_rotations_saved"] += gain
    counts["free_blue"] += len(free_blue)
    for f, j in free_blue.items():
        rotation[spine(frames[j][0])] = f
    dirty = union(
        by_red[e] | second[e] | third.get(e, 0) for e in active - set(rotation)
    )
    blocks = {e: by_red[e] | second[e] | opp for e, opp in rotation.items()}
    clean = [
        t
        for t in p
        if not (t & union(free_top.values()))
        and (core & t).bit_count() == 1
        and not (dirty & t)
        and not (t & union(free_blue))
    ]
    RHS = (
        2 * len(p)
        - len(A)
        - 3 * len(pp)
        + len(by_red)
        - 2 * len(q)
        + 4 * len(roots)
        + len(free_blue)
        - 2 * len(deeper)
        - len(free_top)
    )
    assert len(clean) >= RHS
    chosen = []
    used = set()
    for t in clean:
        resources = {("core", u) for u in ordinary if t & u}
        resources.update(("block", e) for e, m in blocks.items() if t & m)
        if not (resources & used):
            chosen.append(t)
            used.update(resources)
    assert 9 * len(chosen) >= len(clean)
    booklist = []
    for u in ordinary:
        booklist.append([u] + [t for t in chosen if t & u])
    for red, back in second.items():
        if red in blocks:
            b = blocks[red]
            forbidden = union(t & b for t in chosen)
            pages = [t for t in tris if t & b == t and not t & forbidden]
            assert len(pages) >= 2
            booklist.append(pages[:2])
        else:
            booklist.append(
                [by_red[red], back] + ([third[red]] if red in third else [])
            )
    supports = [union(book) for book in booklist]
    assert sum(m.bit_count() for m in supports) == union(supports).bit_count()
    cover = 0
    for book in booklist:
        if len(book) == 1:
            cover |= book[0]
        else:
            cover |= book[0] & book[1]
            if len(book) == 2:
                cover |= graph & opposite(*book, edges)
    missed = [t for t in tris if not cover & t]
    assert all(any(not page & t for page in book) for t in missed for book in booklist)
    gap = len(p) - len(A) - len(pp)
    assert len(next(optimum_packings(missed, False))) <= 8 * gap
    repaired = cover
    locked = set()
    accepted = 0
    for t in tris:
        if repaired & t:
            continue
        accepted += 1
        repaired |= t
        for i, book in enumerate(booklist):
            if i not in locked and t & supports[i]:
                repaired |= next(page for page in book if not t & page)
                locked.add(i)
    assert all(repaired & t for t in tris)
    counts["repair_triangles"] += accepted
    assert accepted <= gap and repaired.bit_count() <= cover.bit_count() + 9 * gap
    assert cover.bit_count() <= 3 * (len(A) + len(pp)) - len(q) - len(deeper) - len(
        chosen
    )
    counts["book_systems"] += 1
    counts["roots"] += root_count
    counts["extra_books"] += len(chosen)
    check_pruning(
        n, graph, tris, old, A, pp, q, counts, thorough or n <= 7, orig, free_top
    )


def test_decomposition(n, g, counts, thorough=False, find_max_a=False):
    tris = [t for t in masks(n) if t & g == t]
    # On small inputs enumerate all largest original packings, then retain
    # precisely those maximizing the number of disjoint type-1 triangles.
    choices = []
    best_a = -1
    for p in optimum_packings(tris, thorough or find_max_a):
        orig = union(p)
        one = [t for t in tris if (t & orig).bit_count() == 1]
        for A in optimum_packings(one, thorough):
            if len(A) > best_a:
                choices.clear()
                best_a = len(A)
            if len(A) == best_a:
                choices.append((p, A))
    if find_max_a and not thorough:
        choices = choices[:1]
    for p, A in choices:
        orig = union(p)
        front = [next(t for t in p if t & back) for back in A]
        doubles = list(zip(front, A))
        singles = [t for t in p if t not in front]
        outside, owners, gain, defects = rotate_books(
            g, tris, singles, doubles, geometry(n)[0]
        )
        assert 6 * gain >= len(A) - len(outside) - 7 * defects
        free_top = {f: union(doubles[j]) | f for f, j in outside.items()}
        old = orig & ~union(free_top.values())
        # A sampled first packing need not maximize a. If the recoloring
        # premise fails, recompute the extremal choice for this graph.
        nonfree = union(t for t in A if not t & union(free_top.values()))
        external = [
            t for t in tris if all((t & block) != t for block in free_top.values())
        ]
        valid = all(t & old for t in external) and all(
            (t & old).bit_count() >= 2 for t in external if not (t & nonfree)
        )
        if not valid:
            assert not (thorough or find_max_a)
            counts["sampled_initial_choices_recomputed"] += 1
            test_decomposition(n, g, counts, find_max_a=True)
            continue
        counts["top_rotations_saved"] += gain
        counts["free_top"] += len(free_top)
        ae = union(A)
        survive = [t for t in tris if not t & ae]
        kept = [t for t in p if not t & ae]
        assert len(kept) == len(p) - len(A)
        assert len(next(optimum_packings(survive, False))) == len(kept)
        radix = len(tris) + 1
        weights = [1 + radix * ((t & old).bit_count() == 2) for t in survive]
        for pp in optimum_packings(survive, thorough, weights):
            bstar = [t for t in pp if (t & old).bit_count() == 2]
            hit = sum(bool(t & union(bstar)) for t in kept)
            gap = len(kept) - len(pp)
            assert hit >= len(bstar) + gap
            if gap:
                counts["positive_deficit"] += 1
            counts["decompositions"] += 1
            residual = [t for t in survive if not t & (union(pp) & old)]
            test_residual(residual, ~old, counts, all_ties=thorough)
            for q in optimum_packings(residual, thorough):
                inspect_books(n, g, tris, p, A, pp, q, counts, thorough, free_top)


def structural_tests(six_all=False):
    for n in (4, 5, 6):
        print(f"residual supports n={n}: {census_residual(n)}", flush=True)
    total = Counter()
    for n in (4, 5, 6) if six_all else (4, 5):
        for graph in range(1 << len(geometry(n)[0])):
            test_decomposition(n, graph, total, True)
    print(
        f"all decompositions through n={n}: {dict(sorted(total.items()))}", flush=True
    )
    large = Counter()
    # Four old triangles on the spokes of K4. Two additional triangles
    # through pendant vertices block the old pages and expose a root.
    edges = geometry(8)[0]

    def face(*v):
        return sum(1 << edges.index(tuple(sorted(e))) for e in combinations(v, 2))

    p = [face(0, 2, 4), face(1, 2, 5), face(0, 3, 6), face(1, 3, 7)]
    supplement = [face(2, 4, 5), face(3, 6, 7)]
    graph = union([*p, *supplement, face(0, 1, 2), face(0, 2, 3)])
    special = Counter()
    test_decomposition(8, graph, special, True)
    assert special["roots"] > 0
    print(f"root gadget: {dict(sorted(special.items()))}", flush=True)
    for _, n, colors in structured():
        # Dense blowups have many equivalent packings. Graphs of order at most
        # nine and the wheel/book families also exercise the uncolored routines.
        if n > 9 and sum(bool(c) for c in colors) > 26:
            continue
        test_decomposition(n, sum(1 << i for i, c in enumerate(colors) if c), large)
    rng = Random(16381)
    for n in range(6, 13):
        for _ in range(100):
            density = rng.uniform(0.25, 0.68)
            graph = sum(
                1 << e for e in range(len(geometry(n)[0])) if rng.random() < density
            )
            test_decomposition(n, graph, large)
    print(
        f"structured and random decompositions: {dict(sorted(large.items()))}",
        flush=True,
    )


def final_rows(n, t, a, m, b, c, d, rho, h0, h1, r, y, u, v, ell, g, pA, ellA, gA):
    s = n - a - m
    L = 3 * (a + m) - b
    defect = c - r - v
    return (
        t - 3 * n + a + pA + gA,
        4 * t - 6 * n - 8 * a - 6 * b + 4 * c - rho - F(u, 2) + 2 * ellA,
        t - L - 3 * c + 2 * d - h1 + rho + h0,
        t - L - 2 * c - 3 * d + h1,
        t - 3 * (a + m) + c + d + y - 9 * s,
        2 * n - a - 3 * m + b - 2 * c + 4 * r + ell - 2 * d - 9 * y - ellA,
        r - rho,
        t - 3 * (a + m) + 2 * c - r - v + g,
        v - ell - 2 * d - 6 * defect - 6 * g,
        v + u - h0,
        -s,
        h1 - d,
        a - ellA - 7 * pA - 6 * gA,
    )


def record_certificate():
    weights = (1575, 244, 788, 600, 684, 76, 544, 1208, 60, 788, 3912, 188, 225)
    coeff = tuple(
        sum(
            w * z
            for w, z in zip(
                weights, final_rows(*(int(i == j) for i in range(19))), strict=True
            )
        )
        for j in range(19)
    )
    print("integer dual multipliers:", weights)
    print("combined coefficients:", tuple(map(int, coeff)))
    assert coeff[:2] == (-16105, 5831) and all(z >= 0 for z in coeff[2:])
    point = (
        11662,
        32210,
        2429,
        9233,
        8096,
        2602,
        58,
        1268,
        1160,
        58,
        1268,
        116,
        0,
        1160,
        0,
        0,
        347,
        0,
        0,
    )
    assert final_rows(*point) == (0,) * 13
    n, t, a, m, b, c, d, rho, h0, h1, r, y, u, v, ell, g, pA, ellA, gA = point
    assert a + m <= n and b <= m and c <= b and d + rho + h0 <= c and h1 <= d
    assert u <= h0 and ell <= v and pA + ellA <= a and t + n > 0
    print("tight ray:", point)
    print("C = 16105/5831; improvement over 81/29 =", F(81, 29) - F(16105, 5831))


def overlapping_gadgets():
    edges = geometry(7)[0]

    def face(*v):
        return sum(1 << edges.index(tuple(sorted(e))) for e in combinations(v, 2))

    def edge(a, b):
        return 1 << edges.index(tuple(sorted((a, b))))

    def run(red, frames, extra):
        graph = union(x for book in frames for x in book) | union(extra) | red
        ts = [t for t in masks(7) if (t & graph) == t]
        assert all((t & red).bit_count() <= 1 for t in ts)
        weight = [1 + (len(ts) + 1) * bool(t & red) for t in ts]
        pp = next(optimum_packings(ts, False, weight))
        outside, owners, saved, defects = (
            rotate_books(graph, ts, [], frames, edges) if not extra else ({}, {}, 0, 0)
        )
        return sum(bool(t & red) for t in pp), len(pp), saved

    helper = [(face(0, 1, 2), face(0, 1, 3)), (face(4, 5, 0), face(4, 5, 1))]
    red = edge(0, 1) | edge(2, 3) | edge(4, 5)
    b, m, _ = run(red, helper, [])
    bp, mp, _ = run(red, helper, [face(4, 5, 6)])
    assert (b, m, bp) == (2, 2, 3)
    helper_graph = union(x for book in helper for x in book) | red
    helper_ts = [t for t in masks(7) if t & helper_graph == t]
    hc = Counter()
    check_pruning(
        7,
        helper_graph,
        helper_ts,
        helper_graph & ~red,
        [],
        [x[0] for x in helper],
        [x[1] for x in helper],
        hc,
        True,
        helper_graph & ~red,
        {},
    )
    assert hc["cut_covers"] == 64
    print(f"helper gadget: (b,m)=({b},{m}); with a third helper page: ({bp},{mp})")
    blue = [(face(0, 1, 2), face(0, 1, 3)), (face(2, 4, 3), face(2, 4, 5))]
    red = edge(0, 1) | edge(2, 4)
    # Complete the two four-vertex blocks with blue opposites.
    graph = union(x for book in blue for x in book) | edge(2, 3) | edge(3, 5)
    ts = [t for t in masks(7) if t & graph == t]
    assert all((t & red).bit_count() <= 1 for t in ts)
    weights = [1 + (len(ts) + 1) * bool(t & red) for t in ts]
    pp = next(optimum_packings(ts, False, weights))
    assert len(pp) == sum(bool(t & red) for t in pp) == 2
    _, _, saved, _ = rotate_books(graph, ts, [], blue, edges)
    assert saved == 1
    ts2 = [t for t in masks(7) if t & (graph | face(0, 1, 6)) == t]
    weights = [1 + (len(ts2) + 1) * bool(t & red) for t in ts2]
    pp2 = next(optimum_packings(ts2, False, weights))
    assert len(pp2) == 3 and sum(bool(t & red) for t in pp2) == 2
    print(
        "overlapping blue-opposite books: 4 default edges, 3 after rotation; third page raises m=2 to m=3 at b=2"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--six-all",
        action="store_true",
        help="check maximum-a initial packing choices on each six-vertex graph",
    )
    record_certificate()
    overlapping_gadgets()
    structural_tests(parser.parse_args().six_all)
