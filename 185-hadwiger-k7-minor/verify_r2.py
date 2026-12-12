#!/usr/bin/env python3
"""Track 185. Exact finite part of R2_REPORT.md. Python >= 3.10, no inputs.

All edges are undirected. Graph rows are integer masks with bit 0 for vertex 0.
The local certificate is data, never a list of trusted "pass" flags.
"""

from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as Q
from itertools import combinations as choose, permutations, product
from math import comb

if not __debug__:
    raise RuntimeError("The verifier requires assertions. Do not use -O.")


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def mask(xs):
    return sum(1 << x for x in xs)


def adj(g, i, j):
    return (g[i] >> j) & 1


def edges(g):
    return [(i, j) for i in range(len(g)) for j in range(i) if adj(g, i, j)]


def graph(n, es):
    a = [0] * n
    for i, j in es:
        assert 0 <= i < n and 0 <= j < n and i != j
        a[i] |= 1 << j
        a[j] |= 1 << i
    return tuple(a)


def complement(g):
    return tuple((((1 << len(g)) - 1) ^ (1 << i)) ^ v for i, v in enumerate(g))


def cliques(g, k, allowed=None):
    if allowed is None:
        allowed = (1 << len(g)) - 1
    if k == 0:
        yield ()
        return
    while allowed.bit_count() >= k:
        v = (allowed & -allowed).bit_length() - 1
        allowed ^= 1 << v
        for c in cliques(g, k - 1, allowed & g[v]):
            yield (v,) + c


def relabel(g, order):
    return tuple(mask(i for i, y in enumerate(order) if adj(g, x, y)) for x in order)


def canonical(g):
    """Refine a vertex partition and minimize over all nontrivial choices.
    The sole symmetry shortcut uses genuine transpositions of twins.
    """

    def descend(cells):
        while True:
            out = []
            for block in cells:
                if block.bit_count() == 1:
                    out.append(block)
                    continue
                groups = defaultdict(int)
                for v in bits(block):
                    key = tuple((g[v] & cell).bit_count() for cell in cells)
                    groups[key] |= 1 << v
                out.extend(groups[key] for key in sorted(groups))
            if len(out) == len(cells):
                break
            cells = out
        if len(cells) == len(g):
            return relabel(g, [b.bit_length() - 1 for b in cells])
        b = min((c for c in cells if c.bit_count() > 1), key=int.bit_count)
        j = cells.index(b)
        choices = []
        for v in bits(b):
            if all((g[u] ^ g[v]) & ~((1 << v) | (1 << u)) for u in choices):
                choices.append(v)
        return min(descend(cells[:j] + [1 << v, b ^ (1 << v)] + cells[j + 1 :]) for v in choices)

    return descend([(1 << len(g)) - 1])


def generate(n, alpha):
    """All n-vertex graphs of max degree <=4 and independence number <=alpha."""
    layer = {()}
    layers = [layer]
    for m in range(n):
        nxt = set()
        for g in layer:
            deg = [a.bit_count() for a in g]
            saturated = mask(i for i, d in enumerate(deg) if d == 4)
            anti = [mask(c) for c in cliques(complement(g), alpha)]
            for k in range(min(m, 4, min(deg, default=0) + 1) + 1):
                need = mask(i for i, d in enumerate(deg) if d < k)
                for ns in choose(range(m), k):
                    b = mask(ns)
                    if b & saturated or (b & need) != need:
                        continue
                    if any(not (a & b) for a in anti):
                        continue
                    rows = list(g) + [b]
                    for i in ns:
                        rows[i] |= 1 << m
                    h = tuple(rows)
                    nxt.add(canonical(h))
        layer = nxt
        layers.append(nxt)
    independent_generation(layers, alpha)
    return layer


def independent_generation(layers, alpha):
    """Prove coverage again by adjoining a maximum-degree vertex. Test
    isomorphism by direct backtracking against existing representatives.
    This routine uses no canonical labeling or clique enumeration.
    """

    def sets(rows):
        return tuple(frozenset(v for v in range(len(rows)) if row & (1 << v)) for row in rows)

    def signature(g):
        return tuple((len(n), tuple(sorted((len(g[v]), len(n & g[v])) for v in n))) for n in g)

    def match(g, sig, h, tag):
        options = [[j for j, s in enumerate(tag) if s == z] for z in sig]
        order = sorted(range(len(g)), key=lambda i: (len(options[i]), -len(g[i])))

        def rec(images):
            if len(images) == len(g):
                return True
            i = order[len(images)]
            for j in options[i]:
                if j not in images and all(
                    (v in g[i]) == (w in h[j]) for v, w in zip(order, images)
                ):
                    if rec(images + [j]):
                        return True
            return False

        return rec([])

    def independent(g, available, size):
        if len(available) < size:
            return False
        if size <= 1:
            return True
        x = next(iter(available))
        after = available - {x}
        return independent(g, after - g[x], size - 1) or independent(g, after, size)

    assert layers[0] == {()}
    count = 0
    for m, old in enumerate(layers[:-1]):
        group = defaultdict(list)
        for t in layers[m + 1]:
            h = sets(t)
            assert all(i not in h[i] and all(i in h[j] for j in h[i]) for i in range(m + 1))
            tag = signature(h)
            group[tuple(sorted(tag))].append((h, tag))
        all_old = set(range(m))
        reached = set()
        for a in old:
            g = sets(a)
            for k in range(max(map(len, g), default=0), min(4, m) + 1):
                for nb in choose((v for v in all_old if len(g[v]) < k), k):
                    ns = set(nb)
                    if independent(g, all_old - ns, alpha):
                        continue
                    new = tuple(g[i] | {m} if i in ns else g[i] for i in range(m)) + (
                        frozenset(ns),
                    )
                    sig = signature(new)
                    for h, tag in group[tuple(sorted(sig))]:
                        if match(new, sig, h, tag):
                            reached.add(h)
                            break
                    else:
                        raise AssertionError(("Missing maximum-degree extension", new))
                    count += 1
        assert len(reached) == len(layers[m + 1])
    assert count == {(8, 2): 178, (9, 3): 11347}[len(layers) - 1, alpha]
    print(
        "Maximum-degree extension audit:", len(layers) - 1, "vertices,", count, "checks", flush=True
    )


def demands(g):
    """Every tight independent set and every assignment to neighboring roots."""
    for independent in cliques(complement(g), len(g) - 6):
        roots = tuple(i for i in range(len(g)) if i not in independent)
        assignment = [tuple(bits(g[v])) or (None,) for v in independent]
        for owners in product(*assignment):
            groups = {r: [r] for r in roots}
            for v, r in zip(independent, owners):
                if r is not None:
                    assert r in roots and adj(g, v, r)
                    groups[r].append(v)
            yield graph(
                6,
                [
                    (i, j)
                    for i, j in choose(range(6), 2)
                    if not any(adj(g, v, w) for v in groups[roots[i]] for w in groups[roots[j]])
                ],
            )


def matching(g, free=63):
    if not free:
        return True
    v = next(bits(free))
    return any(matching(g, free ^ (1 << v) ^ (1 << w)) for w in bits(free & g[v]))


@cache
def reduction(q):
    """0 for the Stage 1 test, 1 for the two-tree lemma, 2 for neither."""
    free = 63
    while True:
        v = next((i for i in bits(free) if (q[i] & free).bit_count() <= 1), None)
        if v is None:
            break
        free ^= 1 << v
    if sum((q[i] & free).bit_count() for i in bits(free)) <= 12:
        return 0
    for x, y in choose(bits(free), 2):
        other = free ^ (1 << x) ^ (1 << y)
        if not adj(q, x, y) and all(not (q[i] & other) for i in bits(other)):
            return 1
    return 2


# The nine centered graphs in the partition table. The other sixteen are regenerated.
# A three-digit word denotes a triangle. A two-digit word denotes one edge.
CENTERS = {
    1: "234 156 078",
    2: "456 237 018 87",
    3: "056 347 128 76 85",
    4: "345 067 128 86 87",
    7: "234 156 078 76 85",
    13: "456 237 018 76 84 85",
    14: "145 237 068 76 84 85",
    15: "234 157 068 76 85 87",
    20: "056 347 128 75 76 83 84",
}


def center_graph(words):
    return graph(9, [e for t in words.split() for e in choose(map(int, t), 2)])


H = {i: center_graph(words) for i, words in CENTERS.items()}


def union_bound(g):
    return max((g[i] | g[j]).bit_count() for i, j in edges(g)) <= 6


def local():
    d8 = generate(8, 2)
    assert len(d8) == 8
    only = {g for g in d8 if not any(reduction(q) == 0 for q in demands(g))}
    patterns = {
        canonical(graph(8, [e for n in (range(a), range(a, 8)) for e in choose(n, 2)]))
        for a in (3, 4)
    }
    assert only == patterns
    d9 = generate(9, 3)
    r = [g for g in d9 if not any(cliques(g, 4))]
    assert (len(d9), len(r)) == (1240, 929)
    hard = sorted(
        (g for g in r if not any(reduction(q) == 0 for q in demands(g))),
        key=lambda g: (len(edges(g)), g),
    )
    assert len(hard) == 25
    assert len(list(cliques(complement(hard[0]), 3))) == 27
    with_trees, clean = [], []
    failed_union = []
    minimum, ties, first = Counter(), defaultdict(list), defaultdict(list)
    for i, g in enumerate(hard, 1):
        assert g == canonical(g)
        low = [j for j in range(9) if g[j].bit_count() == 2]
        assert len(low) >= 3 and any(set(t) & set(low) for t in cliques(g, 3))
        assert min(row.bit_count() for row in g) == 2
        allq = set(demands(g))
        choices = [q for q in allq if matching(complement(q))]
        best = min(choices, key=lambda q: (len(edges(q)), q))
        m = len(edges(best))
        minimum[m] += 1
        for q in {canonical(x) for x in choices if len(edges(x)) == m}:
            ties[q].append(i)
        first[canonical(best)].append(i)
        if any(reduction(q) == 1 for q in allq):
            with_trees.append(i)
        else:
            parts(g)  # all sixteen, even before imposing the union bound
            if union_bound(g):
                clean.append(i)
                assert g == H[i]
            else:
                failed_union.append(i)
    assert minimum == {8: 19, 9: 3, 10: 2, 12: 1}
    assert with_trees == [5, 8, 11, 16, 17, 18, 22, 24, 25]
    assert clean == sorted(H)
    assert failed_union == [6, 9, 10, 12, 19, 21, 23]
    assert (len(first), len(ties)) == (10, 11)
    print("Minimum Q classes, including ties. First = lexicographic Stage 1 choice.")
    for q in sorted(ties, key=lambda x: (len(edges(x)), x)):
        print(" ", q, "all", ties[q], "first", first[q])
    # A vertex on a five-clique in the robust region.
    kept, exceptions = [], []
    for g in d9:
        fours = list(cliques(g, 4))
        if not fours or any(cliques(g, 5)) or not union_bound(g):
            continue
        if any(reduction(q) < 2 for q in demands(g)):
            continue
        if not any(all(g[x].bit_count() == 3 for x in c) for c in fours):
            assert any(set(c).isdisjoint(d) for c, d in choose(fours, 2))
            exceptions.append(g)
        kept.append(g)
    assert (len(kept), len(exceptions)) == (14, 1)
    print(
        "Neighborhoods:",
        len(d8),
        len(d9),
        len(r),
        len(hard),
        "two trees eliminate",
        with_trees,
        "clean remainder",
        clean,
        "on a five-clique",
        len(kept),
        flush=True,
    )


def preliminary():
    for n in range(15, 19):
        excess = 2 * n - 30
        assert excess <= 6 and 7 + Q(16 + excess, 2) <= 18
        assert 5 * 4 - 10 - 3 > n - 15
    assert [i for i in range(5) if i < 2 or 8 - i <= 4] == [0, 1, 4]
    assert 4 + 4 - 5 >= 2 and 15 - 3 >= 12
    for omitted in choose(range(6), 3):
        assert all(any(o not in xy for o in omitted) for xy in choose(range(6), 2))
    for a in (0, 1):
        assert 30 - 2 * a - (12 - 2 * a) == 18
        assert 15 - a + 2 >= 16 and 30 - a + 2 * 2 >= 33
    assert 16 + 28 - 20 - 10 >= 13  # two columns of the seven-cut argument
    assert 16 - 20 + 1 - 5 >= -4 * 3 - 10
    assert 16 - 30 >= -4 * 3 - 10
    # The entries below encode categories (<5, 5 to 6, >=7).
    for a, b, c, d in product((4, 6, 7), repeat=4):
        if min(max(a, b), max(c, d)) < 6 or min(max(a, c), max(b, d)) < 7:
            continue
        assert any((x >= 6 and y == 7) or (x == 7 and y >= 6) for x, y in [(a, d), (b, c)])


def cut_check():
    # If |B|=8 and the three spare cut vertices have at most five contacts,
    # these lower bounds contradict the sum of internal edge codegrees.
    for e in range(29):
        d = 66 - 2 * e
        if d > 32:
            continue
        internal = Q((2 * e) ** 2, 8) - 8 * e
        external = Q(d * d, 8) - Q(d, 2) - 4 * (28 - e)
        assert internal + external - 4 * e == (e - 20) ** 2 - Q(1, 2)
        assert internal.denominator <= 2
        # The internal contribution is three times the number of triangles.
        rounded = -3 * ((-internal) // 3)
        assert rounded + external > 4 * e


def parts(g):
    partitions = [ts for ts in choose(cliques(g, 3), 3) if len(set().union(*ts)) == 9]
    assert len(partitions) == 1
    return partitions[0]


PAY = {"222": 188, "221": 172, "220": 130, "211": 156, "210": 115, "111": 139, "110": 105}
COST = Q(1, 15)


def star_checks():
    """Graph facts needed to contract two disjoint stars and reinsert their centers."""
    counts = Counter()
    table = {}
    for number, g in H.items():
        triples = [set(t) for t in cliques(complement(g), 3)]
        assert set().union(*parts(g)) == set(range(9))
        rows = [
            "".join(map(str, sorted((4 - g[v].bit_count() for v in triangle), reverse=True)))
            for triangle in parts(g)
        ]
        high = sum(row.bit_count() == 4 for row in g)
        assert sum(r.count("0") for r in rows) == high
        total = sum(Q(PAY[row], 1000) for row in rows) + COST * high
        assert total >= Q(1, 2)
        table[number] = (sorted(rows, reverse=True), total)
        for y in range(9):
            c = g[y].bit_count()
            counts[c] += 1
            L = set(bits(g[y]))
            degrees = sorted((g[z] & g[y]).bit_count() for z in L)
            if c == 2:
                assert degrees == [1, 1]
            elif c == 3:
                assert degrees in ([0, 1, 1], [1, 1, 2])
                pairs = [set(t) for t in choose(L, 2) if not adj(g, *t)]
                assert pairs
                for pair in pairs:
                    assert any(pair <= t and y not in t for t in triples)
                    assert any(not (pair & t) and y not in t for t in triples)
            else:
                assert c == 4 and degrees in ([1, 1, 1, 1], [1, 1, 2, 2])
                witnesses = []
                for t in triples:
                    if y in t or len(t & L) != 2:
                        continue
                    a, b = L - t
                    if not adj(g, a, b):
                        witnesses.append((t, {a, b}))
                assert witnesses
    # For degree ten the two remaining leaves miss a common private vertex.
    for x, y in product(range(32), repeat=2):
        if x.bit_count() <= 2 and y.bit_count() <= 2:
            assert x | y != 31
    # Actual available-color counts. The first pair is the codegree-three
    # case, the others use the complementary pair at codegree four.
    for d, w, extra in [(9, 3, 0), (8, 2, 1), (9, 2, 1), (10, 3, 1)]:
        available = (7 - 9 + 3 + extra, 7 - d + w + 1)
        assert min(available) >= 1 and max(available) >= 2
    assert counts == {2: 48, 3: 26, 4: 7}
    print("Two-star links by codegree", sorted(counts.items()))
    for i, (roles, total) in table.items():
        print(" ", i, roles, "adjusted price", total)
    print("Minimum adjusted price", min(v for _, v in table.values()), flush=True)


def price_by_center():
    """The separable bound in Section 10. Check the corners, all interior
    integer substitutions and the printed table as rational numbers."""
    expected = {
        "222": ("1/5", "28/135", "47/243", "61/324"),
        "221": ("209/1080", "1217/6480", "169/972"),
        "220": ("2/15", "887/6480", "127/972"),
        "211": ("743/4320", "203/1296"),
        "210": ("137/1080", "25/216"),
        "111": ("481/3456",),
        "110": ("91/864",),
    }
    empty = Q(3, 4)
    gamma = {1: Q(), 2: Q(7, 32), 3: Q(1, 4), 4: Q()}
    for f in (2, 3, 4):
        for j in range(5 - f):
            assert 1 - empty**j >= j * gamma[f]
        # Column contributions used when two centers are present.
        for listed, x, y in product((False, True), range(3), range(3)):
            signs = sum((int(listed) if digit else -1) for digit in (x, y))
            assert signs <= 2 * int(listed and min(x, y) > 0)
    assert set(expected) == set(PAY)
    for role, price in PAY.items():
        a = Q(48 + int(role != "222"), 36)
        minima = []
        for f in range(1, 2 + role.count("2")):
            A, B, zero = role.count("2") - f + 1, role.count("1"), role.count("0")
            p = {m: Q(comb(f - 1, m - 1) * 2 ** (f - m), 3**f) for m in range(1, f + 1)}
            assert sum(p.values()) == Q(1, 3)
            base = sum(p[m] * ((m - 1) * a / 2 - Q(comb(m - 1, 2), m)) for m in p)

            def value(t, u):
                solo = (a - Q(13, 18)) * (1 - empty**t) + Q(13, 18) * (1 - empty ** (t + u))
                pair = Q(2, 9) * gamma[f] * (t + u - zero)
                return Q(A + B - t - u, 15) + base + p[1] * solo + p.get(2, 0) * pair

            corner = min(value(t, u) for t, u in product((0, A), (0, B)))
            assert corner == min(value(t, u) for t, u in product(range(A + 1), range(B + 1)))
            assert corner >= Q(price, 1000)
            minima.append(corner)
        assert tuple(minima) == tuple(map(Q, expected[role]))
    assert sum(map(len, expected.values())) == 16
    print("Hand calculation: all 16 price minima and every substitution verified.", flush=True)


def evaluate_block(rows):
    """First proof of the local inequality. Integers with denominator 36
    for group scores, followed by exact rational two-point averages.
    """
    f = len(rows)
    labels = ["2" * (f - 1) + "".join(map(str, sorted(row, reverse=True))) for row in rows]
    rhs = Q(sum(PAY[s] for s in labels), 1000)
    net = {}
    for i, j in choose(range(4), 2):
        if i >= f:
            continue
        w = 2 if j < f else rows[i][j - f]
        better = labels[i] != "222" or (j < f and labels[j] != "222")
        net[i, j] = (0, 26, 49 if better else 48)[w]
    scores = [0] * 16
    for subset in range(1, 16):
        vs = tuple(bits(subset))
        scores[subset] = max(scores[subset ^ (1 << x)] for x in vs)
        if len(vs) >= 2 and sum(x >= f for x in vs) <= 1:
            raw = sum(net[e] for e in choose(vs, 2)) - 36 * comb(len(vs) - 1, 2)
            scores[subset] = max(scores[subset], raw)
    for absent in range(1 << (4 - f)):
        rebate = COST * sum(row[j] > 0 for row in rows for j in bits(absent))
        probability = [Q(1, 3)] * f + [Q() if absent >> j & 1 else Q(1, 4) for j in range(4 - f)]
        values = scores
        for p in probability:
            values = [(1 - p) * a + p * b for a, b in zip(values[::2], values[1::2])]
        assert len(values) == 1
        slack = values[0] / 36 + rebate - rhs
        assert slack >= 0, (rows, absent, slack)
        yield slack


def certificate():
    """All arrays of noncenter weights with a permitted sorted row at each center."""
    total = 0
    minima = []
    for f in range(1, 5):
        allowed = [
            r
            for r in product(range(3), repeat=4 - f)
            if "2" * (f - 1) + "".join(map(str, sorted(r, reverse=True))) in PAY
        ]
        cases = list(product(allowed, repeat=f))
        slack = [d for rows in cases for d in evaluate_block(rows)]
        assert len(cases) == (20, 64, 27, 1)[f - 1]
        assert len(slack) == len(cases) * (1 << (4 - f))
        total += len(slack)
        minima.append(min(slack))
        print(
            "Block check:",
            f,
            "centers,",
            len(cases),
            "arrays,",
            len(slack),
            "inequalities, minimum slack",
            min(slack),
        )
    assert minima == [Q(77, 432000), Q(103, 81000), Q(89, 20250), Q(11, 10125)]
    assert total == 471
    print("All", total, "local inequalities verified.", flush=True)


def independent_blocks():
    """Direct enumeration of named subsets and outcomes. Only PAY is shared
    with the main certificate code. No subset recursion or bit indexing.
    """
    four = {0, 1, 2, 3}
    subsets = [set(s) for k in range(5) for s in choose(range(4), k)]
    count = 0
    minimum = Q(1)
    for f in range(1, 5):
        centers, others = set(range(f)), set(range(f, 4))
        possible = {
            (word, perm[f - 1 :])
            for word in PAY
            for perm in permutations(word)
            if all(c == "2" for c in perm[: f - 1])
        }
        for data in product(sorted(possible), repeat=f):
            due = sum(PAY[key] for key, _ in data)
            value = {}
            for x in centers:
                for y in four - {x}:
                    pair = frozenset((x, y))
                    w = 2 if y in centers else int(data[x][1][y - f])
                    # Recompute half the interaction bound per private neighbor.
                    special = w == 2 and data[x][0] != "222"
                    m = 4 + w
                    charge = w * Q(1, 2) * ((m - int(special)) * Q(1, 9) + int(special) * Q(1, 12))
                    value[pair] = max(value.get(pair, Q()), w - charge)
            options = [(set(), Q())]
            for group in subsets:
                if len(group) < 2 or len(group & others) > 1:
                    continue
                amount = sum(v for link, v in value.items() if link <= group)
                amount -= {2: 0, 3: 1, 4: 3}[len(group)]
                options.append((group, amount))
            for unavailable in subsets:
                if not unavailable <= others:
                    continue
                live = others - unavailable
                correction = Q(
                    sum(data[x][1][z - f] != "0" for x in centers for z in unavailable), 15
                )
                expectation = Q()
                total_mass = Q()
                for state in subsets:
                    if state & unavailable:
                        continue
                    chance = Q(
                        2 ** len(centers - state) * 3 ** len(live - state), 3**f * 4 ** len(live)
                    )
                    total_mass += chance
                    expectation += chance * max(gain for group, gain in options if group <= state)
                assert total_mass == 1
                slack = expectation + correction - Q(due, 1000)
                assert slack >= 0, (data, unavailable, slack)
                minimum = min(minimum, slack)
                count += 1
    assert count == 471 and minimum == Q(77, 432000)
    print(
        "Independent direct-outcome audit:",
        count,
        "inequalities, minimum slack",
        minimum,
        flush=True,
    )


def gain_audit():
    """Independent finite stress test for the contraction accounting."""
    cross = 0
    for a, b in product(range(2, 5), repeat=2):
        for rows in product(range(1 << b), repeat=a):
            m = sum(r.bit_count() for r in rows)
            cols = 0
            for row in rows:
                cols |= row
            r = sum(bool(t) for t in rows)
            s = cols.bit_count()
            extra = max(0, m - 1) - (m - r) - (m - s)
            witnesses = sum((x & ~y).bit_count() * (y & ~x).bit_count() for x, y in choose(rows, 2))
            assert extra <= witnesses
            if (a, b, m) == (2, 2, 4):
                assert extra == -1
            if (r, s, m) == (2, 2, 2):
                assert extra == 1 and witnesses == 1
            cross += 1
    # A K4 and any collection of the fourteen nonempty proper subsets as
    # outside neighborhoods. Compare actual edge loss with the face formula.
    cases = 0
    for pick in range(1 << 14):
        ext = [m + 1 for m in bits(pick)]
        weight = {(a, b): 2 - sum(x >> a & x >> b & 1 for x in ext) for a, b in choose(range(4), 2)}
        for subset in range(1, 16):
            k = subset.bit_count()
            if k < 2:
                continue
            outside = ext + [15 ^ (1 << v) for v in bits(15 ^ subset)]
            loss = comb(k, 2) + sum(max(0, (x & subset).bit_count() - 1) for x in outside)
            total = sum(weight[e] for e in choose(bits(subset), 2))
            total -= comb(k - 1, 2)
            assert total <= 5 * (k - 1) - loss
            total += sum((x & subset).bit_count() == 3 for x in ext)
            assert total == 5 * (k - 1) - loss
            cases += 1
    assert cross == (2**4 + 2 * 2**6 + 2 * 2**8 + 2**9 + 2 * 2**12 + 2**16)
    assert cases == 11 * 2**14
    print("Gain audit:", cross, "cross graphs and", cases, "clique collapses", flush=True)


def boundary_audit():
    """Combinatorial and arithmetic endpoints of the fragment argument."""
    # All pairwise intersecting possibilities, including nonmaximal families.
    pairs = [mask(e) for e in choose(range(7), 2)]
    seen = set()

    def extend(family, options):
        family_mask = sum(1 << pairs.index(e) for e in family)
        assert family_mask not in seen
        seen.add(family_mask)
        star = 127
        union = 0
        for e in family:
            star &= e
            union |= e
        if not star:
            assert len(family) == 3 and union.bit_count() == 3
            a, b, c = bits(union)
            d, e, f, g = bits(127 ^ union)
            order = [a, d, b, e, c, f, g]
            assert all(mask([i, j]) not in family for i, j in zip(order, order[1:] + order[:1]))
        for k, e in enumerate(options):
            extend(family + [e], [v for v in options[k + 1 :] if v & e])

    extend([], pairs)
    assert len(seen) == 1 + 21 + 7 * (2**6 - 1 - 6) + comb(7, 3)
    assert 2 * Q(14, 7) == Q(14 - 2, 3) and Q(2, 7) < Q(1, 3)
    # For d >= 11, d/(d-6) <= 11/5 and (d-6)/(d-10) <= 5.
    assert COST * (Q(11, 5) + 5) < Q(1, 2)
    assert Q(1, 6) > COST
    for r in range(6):
        charged = Q(r, 2) + (5 * r * COST - Q(4, 9) * comb(r, 2) if r >= 3 else 0)
        assert charged <= Q(7, 6)
        assert (Q(1, 6) - COST) * 14 + Q(2, 3) > charged
    for r in range(3, 6):
        assert 5 * (r - 1) - comb(r, 2) - (5 - r) * (r - 1) == comb(r, 2)
        assert 1 - Q(5, 9) == Q(4, 9)
    print("Boundary audit:", len(seen), "intersecting families", flush=True)


def tree_audit():
    """Two separate three-vertex multigraphs, four common labels each.
    Repetition is allowed, and (0,0) represents an arbitrary loop."""
    table = []
    for es in product([(0, 0), (0, 1), (0, 2), (1, 2)], repeat=4):
        counts = []
        for keep in range(16):
            p = [0, 1, 2]
            for i in bits(keep):
                x, y = es[i]
                old, new = p[x], p[y]
                p = [new if h == old else h for h in p]
            counts.append(len(set(p)))
        table.append(counts)
    for a, b in product(table, repeat=2):
        cond = all(a[15 ^ m] + b[15 ^ m] - a[15] - b[15] <= m.bit_count() for m in range(16))
        pack = any(a[m] == a[15] and b[15 ^ m] == b[15] for m in range(16))
        assert cond == pack
    print("Two-tree audit:", len(table) ** 2, "multigraph pairs", flush=True)


def rooted_search(g, target):
    """Exhaust rooted connected sets in increasing size bounds.
    A successful assignment is checked again by a different traversal.
    """
    k = len(target)
    extra = ((1 << len(g)) - 1) ^ ((1 << k) - 1)

    def boundary(bag):
        out = 0
        for v in bits(bag):
            out |= g[v]
        return out & ~bag

    def solve(todo, choices, picked):
        if not todo:
            return picked
        v = min(todo, key=lambda x: len(choices[x]))
        rest = todo - {v}
        for bag, out in choices[v]:
            updated = {}
            for w in rest:
                need = adj(target, v, w)
                updated[w] = [
                    (b, p) for b, p in choices[w] if not b & bag and (not need or b & out)
                ]
                if not updated[w]:
                    break
            else:
                found = solve(rest, updated, picked | {v: bag})
                if found is not None:
                    return found
        return None

    frontier = [{1 << i} for i in range(k)]
    choices = [[] for _ in range(k)]
    while any(frontier):
        for i in range(k):
            nxt = set()
            for bag in sorted(frontier[i]):
                out = boundary(bag)
                if out.bit_count() >= target[i].bit_count():
                    choices[i].append((bag, out))
                for v in bits(out & extra):
                    nxt.add(bag | (1 << v))
            frontier[i] = nxt
        model = solve(set(range(k)), choices, {})
        if model is not None:
            bags = [set(bits(model[i])) for i in range(k)]
            for i, bag in enumerate(bags):
                known = {i}
                while True:
                    layer = {v for v in bag if any(adj(g, u, v) for u in known)}
                    if layer <= known:
                        break
                    known |= layer
                assert known == bag
                for j in range(i):
                    assert bag.isdisjoint(bags[j])
                    if adj(target, i, j):
                        assert any(adj(g, u, v) for u in bag for v in bags[j])
            return True
    return False


def routing_audit():
    """Stress controls only. None is used to infer unrestricted routing."""
    theta = graph(7, [(i, (i + 1) % 6) for i in range(6)] + [(6, 0), (6, 3)])
    z = graph(14, [(i + a, j + b) for i, j in edges(theta) for a, b in [(0, 7), (7, 0), (7, 7)]])
    assert not rooted_search(z, theta)
    octa = graph(6, [(x, y) for x, y in choose(range(6), 2) if x // 2 != y // 2])
    tally = []
    for long in ("02 24 04", "02 12 13 03", "02 24 04 25 05"):
        pairs = {tuple(map(int, e)) for e in long.split()}
        assert all(i < j and adj(octa, i, j) for i, j in pairs)
        count = 0
        for pattern in product((False, True), repeat=2 * len(pairs)):
            flips = iter(pattern)
            labels = list(range(6)) * 2 + sorted(set().union(*pairs))
            es = []
            for i, j in choose(range(6), 2):
                if not adj(octa, i, j):
                    continue
                a, b = [i + 6], [j + 6]
                if (i, j) in pairs:
                    a.append(labels.index(i, 12))
                    b.append(labels.index(j, 12))
                    if next(flips):
                        a.reverse()
                    if next(flips):
                        b.reverse()
                path = [i] + [v for pair in zip(b, a) for v in pair] + [j]
                assert len(set(path)) == len(path)
                assert [labels[v] for v in path] == [i, j] * (1 + len(a))
                es += list(zip(path, path[1:]))
            assert next(flips, None) is None
            g = graph(len(labels), es)
            assert all(labels[x] != labels[y] for x, y in edges(g))
            assert rooted_search(g, octa)
            count += 1
        tally.append(count)
    assert tally == [64, 256, 1024]
    print("Routing controls: doubled theta negative, positive cyclic samples", tally, flush=True)


def seven_links():
    """Order-seven neighborhoods, independence <=2, no clique of size four.
    Try all vertex insertions. No codegree restriction is imposed here.
    """
    layer = {()}
    for n in range(7):
        out = set()
        for h in layer:
            pairs = [mask(t) for t in cliques(complement(h), 2)]
            tris = [mask(t) for t in cliques(h, 3)]
            for row in range(1 << n):
                if any(not (p & row) for p in pairs) or any(t & row == t for t in tris):
                    continue
                new = tuple(a | (((row >> i) & 1) << n) for i, a in enumerate(h)) + (row,)
                out.add(canonical(new))
        layer = out
    return sorted(layer, key=lambda g: (len(edges(g)), g))


@cache
def eight_at_seven(link):
    """The eight-neighbor graph at y in the appendix. Vertex 0 is x.
    Vertices 1,2,3 are the ordered common neighbors. Only 4..7 are unnamed.
    """
    seed = [(0, j) for j in (1, 2, 3)] + [(i + 1, j + 1) for i, j in edges(link)]
    pairs = [set((i + 1, j + 1)) for i, j in edges(complement(link))]
    pool = set()
    for raw in range(64):
        es = [e for i, e in enumerate(choose(range(4), 2)) if raw >> i & 1]
        g = graph(4, es)
        if g != min(relabel(g, p) for p in permutations(range(4))):
            continue
        if len(es) == 6 or any(cliques(complement(g), 3)):
            continue
        fixed = graph(8, seed + [(i + 4, j + 4) for i, j in es])
        for box in range(1 << 12):
            h = list(fixed)
            for e in bits(box):
                i, j = 1 + e // 4, 4 + e % 4
                h[i] |= 1 << j
                h[j] |= 1 << i
            h = tuple(h)
            if any(cliques(h, 4)) or any(cliques(complement(h), 4)):
                continue
            if any(
                D <= set(t) or D.isdisjoint(t)
                for t in cliques(complement(h), 3, 254)
                for D in pairs
            ):
                continue
            # The first four positions are fixed individually.
            pool.add(min(relabel(h, (0, 1, 2, 3) + p) for p in permutations(range(4, 8))))
    return tuple(sorted(pool))


def ordered_templates(link):
    base = (2, 1, 0) if len(edges(link)) == 1 else (6, 1, 1)
    p = next(p for p in permutations(range(3)) if relabel(base, p) == link)
    order = (0,) + tuple(x + 1 for x in p) + (4, 5, 6, 7)
    return {relabel(m, order) for m in eight_at_seven(base)}


@cache
def star_signatures(h, other, pinned):
    """Every order of the still-unnamed common neighbors of a pair of 8-vertices.
    Each signature records their graph and the size and common part of each
    possible leaf set. Private vertices of the two stars cannot coincide.
    """
    suffix = set(bits(h[other])) - set(pinned)
    assert set(pinned) <= set(bits(h[other]))
    leaves = [t for k in (1, 2, 3) for t in cliques(complement(h), k, 255 ^ (1 << other))]
    choices = set()
    for p in permutations(suffix):
        order = pinned + p
        leaf_types = {(len(t), mask(i for i, v in enumerate(order) if v in t)) for t in leaves}
        choices.add((relabel(h, order), tuple(sorted(leaf_types))))
    return tuple(sorted(choices))


@cache
def compatible_stars(left, right):
    # Fix one ordering at the left. Every possible matching order at the
    # right is considered, even in the presence of automorphisms.
    link, leaves = left[0]
    for g, other in right:
        if link != g:
            continue
        reducible = False
        for (k, a), (j, b) in product(leaves, other):
            if a & b:
                continue
            first = k - 2 + max(0, b.bit_count() - 1)
            second = j - 2 + max(0, a.bit_count() - 1)
            if min(first, second) >= 1 and max(first, second) >= 2:
                reducible = True
                break
        if not reducible:
            return True
    return False


def eliminate_four(g, trial):
    labels = {i: {y: x + 1 for x, y in enumerate(bits(g[i]))} for i in trial}
    opts = {i: ordered_templates(relabel(g, tuple(bits(g[i])))) for i in trial}
    arcs = [(i, j) for i, j in permutations(trial, 2) if adj(g, i, j)]
    desc = {}
    for i, j in arcs:
        # x and known common neighbors within its open neighborhood are fixed.
        pinned = (0,) + tuple(labels[i][x] for x in bits(g[i] & g[j]))
        for h in opts[i]:
            desc[i, j, h] = star_signatures(h, labels[i][j], pinned)
    while True:
        changed = False
        for i, j in arcs:
            target = {desc[j, i, h] for h in opts[j]}
            kept = {
                s
                for s in {desc[i, j, h] for h in opts[i]}
                if any(compatible_stars(s, t) for t in target)
            }
            allowed = {h for h in opts[i] if desc[i, j, h] in kept}
            if not allowed:
                return True
            if len(allowed) < len(opts[i]):
                changed = True
                opts[i] = allowed
        if not changed:
            return False


def six_color_appendix():
    gs = seven_links()
    assert len(gs) == 9
    sizes = [len(eight_at_seven(t)) for t in ((2, 1, 0), (6, 1, 1))]
    assert sizes == [96, 285]
    counts = []
    for g in gs:
        assert min(row.bit_count() for row in g) >= 3
        candidates = [i for i in range(7) if g[i].bit_count() == 3]
        trials = list(choose(candidates, 4))
        for trial in trials:
            assert eliminate_four(g, trial), (g, trial)
        counts.append(len(trials))
    assert counts == [15, 1, 1, 0, 0, 0, 0, 0, 0]
    for dsum in range(14, 22):
        # If both low-degree exceptional counts are zero, the integral
        # edge excess is >= ceil(3 * excess_degree_above_nine / 8).
        assert (3 * max(0, dsum - 18) + 7) // 8 >= dsum - 19
    print(
        "Six-color appendix:",
        len(gs),
        "links, template counts",
        sizes,
        "all",
        sum(counts),
        "four-neighbor trials eliminated",
        flush=True,
    )


if __name__ == "__main__":
    preliminary()
    local()
    star_checks()
    cut_check()
    boundary_audit()
    tree_audit()
    gain_audit()
    price_by_center()
    certificate()
    independent_blocks()
    routing_audit()
    six_color_appendix()
    print("PASS. All finite claims checked with exact arithmetic.")
