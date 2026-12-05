"""Exhaust weighted first-book systems, joint face choices and actual cut covers."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from random import Random

from r1_stress import geometry, blue_orbits, optima
from r1_certificates import masks, ids, union, opposite, optimum_packings
from r2_certificates import rows


def book_systems(ts, graph, edges, all_ties):
    radix = len(ts) + 2

    def weight(base, paired, marked):
        return ((base * radix + 1) * radix + paired) * radix + marked

    frames = [(t, weight(8, 0, 0), (t,)) for t in ts]
    for j in ids(union(ts)):
        for books in combinations([t for t in ts if t & (1 << j)], 3):
            frames.append((union(books), weight(11, 1, 0), books))
    complete = {}
    for t, u in combinations(ts, 2):
        if not (t & u):
            continue
        five = t | u
        frames.append((five, weight(10, 1, 0), (t, u)))
        f = opposite(t, u, edges)
        if f & graph and five | f not in complete:
            complete[five | f] = tuple(v for v in ts if v & (five | f) == v)
    frames.extend((b, weight(11, 1, 1), ps) for b, ps in complete.items())
    by = {}
    for i, (support, _, _) in enumerate(frames):
        for j in ids(support):
            by.setdefault(1 << j, []).append(i)

    @cache
    def best(av):
        if not av:
            return 0
        e = av & -av
        ans = best(av ^ e)
        for i in by.get(e, []):
            supp, w, _ = frames[i]
            if supp & av == supp:
                ans = max(ans, w + best(av ^ supp))
        return ans

    def build(av):
        if not av:
            yield ()
            return
        e = av & -av
        for i in by.get(e, []):
            supp, w, ps = frames[i]
            if supp & av == supp and w + best(av ^ supp) == best(av):
                for rest in build(av ^ supp):
                    yield (ps,) + rest
                if not all_ties:
                    return
        if best(av) == best(av ^ e):
            yield from build(av ^ e)

    active = union(ts)
    return best(active) // radix**3, build(active)


@cache
def cuts(n):
    edges = geometry(n)[0]
    return tuple(
        sum(1 << i for i, (u, v) in enumerate(edges) if (a >> u ^ a >> v) & 1)
        for a in range(1 << (n - 1))
    )


def rotate(ts, graph, edges, singles, frames, marks, ct, thirds=None):
    thirds = thirds or {}
    sp = [t & u for t, u in frames]
    op = [opposite(t, u, edges) & graph for t, u in frames]
    base = union(singles) | union(sp)
    owners = {}
    # The designated complete books own their free opposite.
    for j in sorted(range(len(frames)), key=lambda j: j not in marks):
        if op[j] and not op[j] & base:
            owners.setdefault(op[j], j)
    reps = set(owners.values())
    supports = [t | u for t, u in frames]
    outside = union(op[j] for j in reps if not op[j] & union(supports))
    arcs = len(reps) - outside.bit_count()
    incoming = [sum(bool(e & support) for e in owners) for support in supports]
    for j in range(len(frames)):
        if j not in reps:
            ct["nonrep_" + ("present" if op[j] else "absent")] += 1
    ct["max_incoming"] = max(ct["max_incoming"], max(incoming, default=0))
    options = []
    for j, s in enumerate(supports):
        if j not in reps:
            options.append([(sp[j], False)])
            continue
        pairs = [
            (1 << a) | (1 << b)
            for a, b in combinations(ids(s ^ sp[j]), 2)
            if set(edges[a]).isdisjoint(edges[b])
        ]
        options.append([(sp[j] | op[j], False), *((p, True) for p in pairs)])
    default = base | union(f for j, f in enumerate(op) if j not in thirds)
    assert all(t & default for t in ts)
    gain = 0
    for choice in product(*options):
        c = union(singles) | union(v for v, _ in choice)
        # Each nonrepresentative already owns its spine. Keep its opposite
        # only if its two internal crosses do not both have a purchased spoke.
        for j in range(len(frames)):
            if j not in reps and op[j] and j not in thirds:
                k = supports[j] | op[j]
                if any(t & k == t and not t & c for t in ts):
                    c |= op[j]
        assert all(t & c for t in ts), (frames, c, ts)
        gain = max(gain, default.bit_count() - c.bit_count())
        ct["rotation_covers"] += 1
    p = len(frames) - len(reps)
    assert all(j not in reps and incoming[j] == 0 for j in thirds)
    assert 3 * gain >= arcs - 4 * (p - len(thirds))
    return p, gain, outside.bit_count()


def check_candidates(original, A, pp, pairs, opp, q1, blue, f, ct):
    thirds = {t & ~blue: t for t in q1}
    sp = [front & back for front, back in pairs]
    U = list(A) + [t for t in pp if t not in [front for front, back in pairs]]
    occupied = union(U) | union(front | back for front, back in pairs) | union(q1)
    nreds = union(pp) & ~blue
    blocks = {}
    reserve = set()
    roots = set()
    free_blue = set()
    for i, edge in enumerate(opp):
        if not edge or edge in blocks:
            continue
        if edge & blue:
            if edge & occupied:
                continue
            free_blue.add(edge)
        elif edge & nreds:
            continue
        else:
            roots.add(edge)
        reserve.add(i)
        blocks[edge] = pairs[i][0] | pairs[i][1] | edge
    dirty = union(
        front | back | thirds.get(sp[i], 0)
        for i, (front, back) in enumerate(pairs)
        if i not in reserve
    )
    candidates = [
        t
        for t in original
        if (t & union(U)).bit_count() == 1 and not t & (dirty | union(free_blue))
    ]
    resources = [
        {("s", i) for i, single in enumerate(U) if single & t}
        | {("b", edge) for edge, block in blocks.items() if block & t}
        for t in candidates
    ]
    conflict = [
        sum(1 << j for j, R in enumerate(resources) if R & row) for row in resources
    ]

    @cache
    def packing(bits):
        if not bits:
            return 0
        j = (bits & -bits).bit_length() - 1
        return max(packing(bits ^ (1 << j)), 1 + packing(bits & ~conflict[j]))

    size = packing((1 << len(resources)) - 1)
    from fractions import Fraction

    assert 8 * size >= len(resources)
    assert sum(Fraction(1, row.bit_count()) for row in conflict) <= size
    a, m, b, c, d = (
        len(A),
        len(pp),
        sum(bool(t & ~blue) for t in pp),
        len(pairs),
        len(q1),
    )
    lower = (
        2 * (len(original) + f)
        - a
        - 3 * m
        + b
        - 2 * c
        + 4 * len(roots)
        + len(free_blue)
        - 2 * d
        - f
    )
    assert len(candidates) >= lower
    ct["candidate_instances"] += 1
    ct["candidate_triangles"] += len(resources)


def evaluate(
    n,
    graph,
    ts,
    top,
    ordinary,
    free,
    singles,
    Afree,
    pp,
    q,
    ct,
    all_ties,
    score,
    tau,
    nu,
    thirds,
):
    edges = geometry(n)[0]
    block = union(union(v) for v in free)
    old = union(singles) | union(front for front, back in ordinary)
    A = tuple(t for front, t in ordinary) + tuple(Afree)
    ae = union(A)
    out = [t for t in ts if not t & ae]
    blue = old
    bp = [t for t in pp if t & ~blue]
    N = union(bp) & ~blue
    pairs = [(next(t for t in bp if t & v & N), v) for v in q]
    sp = [t & v for t, v in pairs]
    opp = [opposite(t, v, edges) & graph for t, v in pairs]
    roots = [i for i, f in enumerate(opp) if f and not f & (blue | N)]
    r = len({opp[i] for i in roots})
    rho = len(roots)
    helper = sum(f in {sp[i] for i in roots} for f in opp)
    sgl = [t for t in bp if not t & union(sp)]
    W = union(sgl) & blue
    outside = [t for t in out if (t & blue).bit_count() == 2]
    spare = {t: [v for v in outside if v & t & N and not v & W] for t in sgl}
    helped = {t for t in sgl if t & N in opp}

    def usable(t, page):
        return not any(
            opp[i] == t & N and page & front and page & back
            for i, (front, back) in enumerate(pairs)
        )

    rich = [t for t in sgl if sum(usable(t, page) for page in spare[t]) >= 3]
    for t in sgl:
        assert len(spare[t]) - sum(
            usable(t, page) for page in spare[t]
        ) <= 2 * opp.count(t & N)
    stem = union(pp) & blue
    S = [t for t in out if not t & stem]
    priv = sum(sum(bool(v & e) for v in S) == 1 for e in sp)
    initial = union(t for t in pp if t not in [f for f, bk in pairs]) | union(sp)
    vv = len({e for e in opp if e & blue and not e & initial})
    assert vv + helper <= priv - rho
    assert len(helped) + helper <= len(q) - r - vv
    for z in outside:
        if z & N:
            continue
        if z & W and not (z & W) & ~union(rich):
            raise AssertionError(("rich deletion", rich, q, z))
    ct["rich_singles"] += len(rich)
    ct["root_books"] += rho
    ct["blue_opposites"] += vv
    ct["free_blocks_in_systems"] += len(free)
    ct["top_triples"] += len(thirds)
    topframes = list(ordinary)
    for ff, aa in zip(free, Afree):
        topframes.append((next(t for t in ff if t != aa), aa))
    p, g, f = rotate(
        ts,
        graph,
        edges,
        singles,
        topframes,
        set(range(len(ordinary), len(topframes))),
        ct,
        thirds,
    )
    assert f == len(free)
    a = len(A)
    b = len(bp)
    c = len(q)
    m = len(pp)
    assert 8 * (a + m) + 2 * c + r <= score
    x = (N & block).bit_count()
    h0 = priv - rho
    tail = [t for t in S if not t & (union(q) & blue)]
    for q1 in optimum_packings(tail, all_ties):
        check_candidates(
            list(singles) + [front for front, back in ordinary],
            A,
            pp,
            pairs,
            opp,
            q1,
            blue,
            f,
            ct,
        )
        d = len(q1)
        h1 = sum(sum(bool(t & v & N) for v in tail) == 1 for t in q1)
        point = (nu, tau, a, m, b, c, d, rho, h0, h1, r, vv, f, p, g, x, len(thirds))
        assert 8 * (a + m) + 2 * c + r + d <= score
        assert all(sum(e * v for e, v in zip(row, point)) <= 0 for row in rows()), point
        # Explicit residual covers and the marked-block lifting rule.
        doubled = union(q1) & N
        qsing = [t for t in q if not t & doubled]
        red_private = union(t & N for t in q if sum(bool(t & s & N) for s in S) == 1)
        alt = union(qsing) & ~red_private | doubled
        for v in q1:
            t = next(t for t in q if t & v & N)
            ff = opposite(t, v, edges) & (graph & ~(ae | stem))
            if ff & ~blue:
                alt |= ff
        assert all(t & alt for t in S)
        cp = union(t for _, t in ordinary) | stem | alt
        for ff, aa in zip(free, Afree):
            k = union(ff)
            hit = k & N
            if hit.bit_count() > 1:
                cp |= aa
            elif hit:
                i = next(
                    i
                    for i in ids(k ^ hit)
                    if set(edges[i]).isdisjoint(edges[hit.bit_length() - 1])
                )
                cp |= hit | 1 << i
            else:
                e = next(ids(k))
                i = next(i for i in ids(k) if set(edges[i]).isdisjoint(edges[e]))
                cp |= 1 << e | 1 << i
        assert all(t & cp for t in ts)
        assert (
            2 * cp.bit_count()
            <= 2 * (3 * (a + m) - b + 3 * c - 2 * d + h1 - priv - f) + x
        )
        ct["residual_covers"] += 1
    # Both cuts, including all simultaneous nonfree A-leg deletions.
    obligations = {}
    for j, (front, back) in enumerate(ordinary):
        if j in thirds:
            continue
        for i in ids(back & ~old):
            e = 1 << i
            obligations[e] = [
                t & old
                for t in ts
                if not t & block and t & ae == e and (t & old).bit_count() == 1
            ]
    fullcuts = (
        cuts(n) if n <= 8 else (cuts(n)[0], cuts(n)[len(cuts(n)) // 3], cuts(n)[-1])
    )
    cost = [0, 0]
    for cross in fullcuts:
        drop = union(
            e
            for e, req in obligations.items()
            if e & cross and all(not edge & cross for edge in req)
        )
        for mode, legs in enumerate((W, W & ~union(rich))):
            cover = (ae & ~block & ~drop) | (block & ~cross) | (blue & ~cross) | legs
            if mode:
                cover |= N & ~cross
            for z in outside:
                if not cover & z:
                    cover |= z & ~blue
            assert all(t & cover for t in ts)
            cost[mode] += cover.bit_count()
        ct["cut_pairs"] += 1
    if n <= 8:
        rhs = (
            108 * len(top)
            + 144 * a
            + 100 * b
            - 58 * c
            + 19 * rho
            + 2 * h0
            - 6 * r
            - 8 * vv
            - 36 * f
            - 27 * x
            + 36 * len(thirds)
        )
        assert 8 * (8 * cost[0] + cost[1]) <= len(fullcuts) * rhs, (point, cost, rhs)
    ct["systems"] += 1


def inspect(n, graph, ct, all_ties=True):
    edges = geometry(n)[0]
    ts = [t for t in masks(n) if t & graph == t]
    nu, tau = optima(tuple(tuple(ids(t)) for t in ts))
    score, systems = book_systems(ts, graph, edges, all_ties)
    for top in systems:
        singles = [b[0] for b in top if len(b) == 1]
        dbl = [b for b in top if len(b) in (2, 3)]
        free = [b for b in top if len(b) == 4]
        for choices in product(*(permutations(d) if all_ties else [d] for d in dbl)):
            ordinary = [(d[0], d[1]) for d in choices]
            thirds = {i: d[2] for i, d in enumerate(choices) if len(d) == 3}
            old = union(singles) | union(f for f, b in ordinary)
            orn = union(b for f, b in ordinary)
            for t in ts:
                if any(t & union(k) == t for k in free):
                    continue
                assert t & old and (t & orn or (t & old).bit_count() >= 2)
            best = (-1, -1)
            kept = []
            for Afree in product(*free):
                ae = orn | union(Afree)
                out = [t for t in ts if not t & ae]
                weight = [1 + (1 + len(ts)) * ((t & old).bit_count() == 2) for t in out]
                for pp in optimum_packings(out, all_ties, weight):
                    val = sum((t & old).bit_count() == 2 for t in pp), len(pp)
                    if val > best:
                        best = val
                        kept = []
                    if val == best:
                        kept.append((Afree, pp))
            for Afree, pp in kept if all_ties else kept[:1]:
                ae = orn | union(Afree)
                S = [t for t in ts if not t & (ae | (union(pp) & old))]
                for q in optimum_packings(S, all_ties):
                    evaluate(
                        n,
                        graph,
                        ts,
                        top,
                        ordinary,
                        free,
                        singles,
                        Afree,
                        pp,
                        q,
                        ct,
                        all_ties,
                        score,
                        tau,
                        nu,
                        thirds,
                    )
    ct["uncolored_orbits"] += 1


def main():
    counts = Counter()
    for n in range(1, 7):
        total = 0
        for graph, multiplicity in blue_orbits(n):
            inspect(n, graph, counts)
            total += multiplicity
        assert total == 1 << len(geometry(n)[0])
        print("order", n, "labeled graphs", total, flush=True)
    print("exhaustive", dict(sorted(counts.items())), flush=True)
    rng = Random(261204)
    sampled = Counter()
    for n in range(7, 11):
        for _ in range(35):
            density = rng.uniform(0.25, 0.55)
            graph = sum(
                1 << i for i, _ in enumerate(geometry(n)[0]) if rng.random() < density
            )
            inspect(n, graph, sampled, False)
    print("random", dict(sorted(sampled.items())), flush=True)


if __name__ == "__main__":
    main()
