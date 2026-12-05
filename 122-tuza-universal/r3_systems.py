"""Finite exact audits of the alternate book score, both tie rules and colored lifts."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from random import Random

from r1_certificates import ids, masks, opposite, optimum_packings, union
from r1_stress import geometry, blue_orbits, optima
from r2_stress import book_systems, cuts


def alternate(ts, graph, edges, most, all_ties):
    frames = [(t, (t,), (8, 1, 0)) for t in ts]
    complete = {}
    for t, u in combinations(ts, 2):
        if not t & u:
            continue
        five = t | u
        frames.append((five, (t, u), (10, 1, 0)))
        other = opposite(t, u, edges)
        if other & graph:
            k = five | other
            if k not in complete:
                complete[k] = tuple(v for v in ts if v & k == v)
    frames.extend(
        (k, pages, (12, 1, 1 if most else -1)) for k, pages in complete.items()
    )
    by = {}
    for data in frames:
        for i in ids(data[0]):
            by.setdefault(i, []).append(data)

    @cache
    def best(av):
        if not av:
            return (0, 0, 0)
        e = av & -av
        ans = best(av ^ e)
        for mask, _, weight in by[e.bit_length() - 1]:
            if mask & av == mask:
                ans = max(ans, tuple(x + y for x, y in zip(weight, best(av ^ mask))))
        return ans

    def build(av):
        if not av:
            yield ()
            return
        e = av & -av
        for mask, pages, w in by[e.bit_length() - 1]:
            if mask & av == mask and tuple(
                x + y for x, y in zip(w, best(av ^ mask))
            ) == best(av):
                for rest in build(av ^ mask):
                    yield (pages,) + rest
                if not all_ties:
                    return
        if best(av ^ e) == best(av):
            yield from build(av ^ e)

    active = union(ts)
    return best(active), build(active)


def marking_cover(books, graph, ts, edges, counts):
    single = union(b[0] for b in books if len(b) == 1)
    ordinary = [b for b in books if len(b) == 2]
    marks = [union(b) for b in books if len(b) == 4]
    paid = single | union(t & u for t, u in ordinary)
    demands = union(opposite(t, u, edges) & graph & ~paid for t, u in ordinary)
    assert demands & ~union(marks) == 0
    for mark in marks:
        match = [
            (1 << i) | (1 << j)
            for i, j in combinations(ids(mark), 2)
            if set(edges[i]).isdisjoint(edges[j])
        ]
        paid |= next(pair for pair in match if mark & demands & ~pair == 0)
    assert all(t & paid for t in ts)
    counts["tidy covers"] += 1


def cut_check(
    n, ts, out, blue, old, marked, ordinary, faces, pp, pairs, op, N, mode, counts, Ntop
):
    marked_count = marked.bit_count() // 6
    new_legs = {}
    ob = union(b[1] for b in ordinary)
    for book in ordinary:
        if len(book) == 3:
            continue
        for i in ids(book[1] & ~old):
            e = 1 << i
            new_legs[e] = [
                t & old
                for t in ts
                if not t & marked and t & ob == e and (t & old).bit_count() == 1
            ]
    bp = [t for t in pp if t & ~blue]
    pairreds = union(a & b for a, b in pairs)
    single = [t for t in bp if not t & pairreds]
    W = union(single) & blue
    rich = 0
    outside = [t for t in out if (t & blue).bit_count() == 2]
    for t in single:
        valid = [
            z
            for z in outside
            if z & t & N and not z & W and all(not (z & a and z & b) for a, b in pairs)
        ]
        if len(valid) >= 3:
            rich |= t & blue
    ro = [i for i, f in enumerate(op) if f and not f & (blue | N)]
    v = len(
        {
            f
            for f in op
            if f & blue
            and not f & (N | union(t for t in pp if t not in {a for a, b in pairs}))
        }
    )
    initial = union(pp) & blue
    remain = [t for t in out if not t & initial]
    priv = sum(sum(bool(z & (a & b)) for z in remain) == 1 for a, b in pairs)
    o = len(ordinary)
    top_a = o + (0 if mode == "B" else marked_count)
    rhs = (
        108 * Ntop
        + 144 * top_a
        + 100 * len(bp)
        - 58 * len(pairs)
        + 13 * len(ro)
        + 2 * (priv - len(ro))
        - 8 * v
        + 36 * sum(len(b) == 3 for b in ordinary)
        + (108 if mode == "B" else -36) * marked_count
    )
    costs = [0, 0]
    for cross in cuts(n):
        drop = union(
            e
            for e, req in new_legs.items()
            if e & cross and all(not edge & cross for edge in req)
        )
        for i, legs in enumerate((W, W & ~rich)):
            bought = (ob & ~drop) | ((blue | marked) & ~cross) | legs
            if i:
                bought |= N & ~cross
            for z in outside:
                if not bought & z:
                    bought |= z & ~blue
            assert all(t & bought for t in ts)
            costs[i] += bought.bit_count()
        counts["cut pairs"] += 1
    assert 8 * (8 * costs[0] + costs[1]) <= len(cuts(n)) * rhs


def residual_witnesses(
    ts,
    ordinarybacks,
    marked,
    marked_faces,
    pp,
    original_blue,
    residual,
    mode,
    counts,
    edges,
):
    mark = union(marked)
    blue = original_blue | mark
    pb = union(pp) & blue
    pfull = union(pp)
    base = ordinarybacks | pb | residual
    fixed = base
    repaired = base
    for k, face in zip(marked, marked_faces):
        hit = pfull & k
        # The two original red-blue triangles of a mark in the E run can
        # occupy different marks; the E lifting test is performed jointly.
        if hit.bit_count() <= 1:
            if hit:
                abit = next(
                    i
                    for i in ids(k ^ hit)
                    if set(edges[i]).isdisjoint(edges[hit.bit_length() - 1])
                )
                local = hit | 1 << abit
            else:
                i = next(ids(k))
                j = next(j for j in ids(k) if set(edges[i]).isdisjoint(edges[j]))
                local = (1 << i) | (1 << j)
            fixed |= local
            repaired |= local
        else:
            fixed |= face
            if mode != "C" or hit.bit_count() != 2:
                repaired |= face
                continue
            # At two hits cover the deleted face and all its external,
            # still-unpurchased witnesses using at most two edges.
            needs = [
                t
                for t in ts
                if t & face and not t & (base | hit) and (t == face or t & k != t)
            ]
            pool = list(ids(union(needs)))
            good = next(
                (
                    ((1 << i) | (1 << j))
                    for i, j in combinations(pool, 2)
                    if all(t & ((1 << i) | (1 << j)) for t in needs)
                ),
                None,
            )
            if good is None and not needs:
                good = 0
            assert good is not None
            repaired |= good
            counts["two-hit witness systems"] += 1
    assert all(t & fixed for t in ts)
    assert all(t & repaired for t in ts)
    counts["flexible covers"] += 1


def audit(n, graph, counts, all_ties=True, all_modes=("C", "B", "E")):
    edges = geometry(n)[0]
    ts = [t for t in masks(n) if t & graph == t]
    nu, tau = optima(tuple(tuple(ids(t)) for t in ts))
    orig, origsys = book_systems(ts, graph, edges, all_ties)
    for mode in all_modes:
        if mode == "C":
            systems = origsys
        else:
            score, systems = alternate(ts, graph, edges, mode == "B", all_ties)
        for top in systems:
            singles = [b[0] for b in top if len(b) == 1]
            mult = [b for b in top if len(b) in (2, 3)]
            marks = [b for b in top if len(b) == 4]
            blocks = list(map(union, marks))
            marked = union(blocks)
            if mode == "B":
                marking_cover(top, graph, ts, edges, counts)
            if mode != "C":
                assert 8 * len(top) + 2 * len(mult) + 3 * len(marks) <= orig
            for orient in product(
                *(permutations(b) if all_ties else [b] for b in mult)
            ):
                ob = union(b[1] for b in orient)
                old = union(singles) | union(b[0] for b in orient)
                blue = old | marked
                for t in ts:
                    if t & ob or any(t & k == t for k in blocks):
                        continue
                    assert (t & blue).bit_count() >= 2
                    if mode == "C":
                        assert (t & old).bit_count() >= 2
                    if mode == "E" and t & marked and (t & (graph & ~blue)):
                        raise AssertionError(("one red on mark", t, top))
                opts = []
                optimum = (-1, -1)
                for faces in [()] if mode == "B" else product(*marks):
                    ae = ob | union(faces)
                    out = [t for t in ts if not t & ae]
                    wt = [1 + (1 + len(ts)) * bool(t & ~blue) for t in out]
                    for pp in optimum_packings(out, all_ties, wt):
                        value = sum(bool(t & ~blue) for t in pp), len(pp)
                        if value > optimum:
                            optimum = value
                            opts = []
                        if value == optimum:
                            opts.append((faces, pp, out))
                for faces, pp, out in opts if all_ties else opts[:1]:
                    b, m = optimum
                    a = len(mult) + (0 if mode == "B" else len(marks))
                    assert a + m <= nu
                    pb = union(pp) & blue
                    N = union(pp) & ~blue
                    S = [t for t in out if not t & pb]
                    assert all((t & blue).bit_count() == 2 and t & N for t in S)
                    for q in optimum_packings(S, all_ties):
                        c = len(q)
                        pairs = [(next(t for t in pp if t & v & N), v) for v in q]
                        remain = graph & ~(ob | union(faces))
                        op = [opposite(t, u, edges) & remain for t, u in pairs]
                        rootops = {f for f in op if f and not f & (blue | N)}
                        r = len(rootops)
                        tail = [t for t in S if not t & (union(q) & blue)]
                        if n <= 7:
                            cut_check(
                                n,
                                ts,
                                out,
                                blue,
                                old,
                                marked,
                                orient,
                                faces,
                                pp,
                                pairs,
                                op,
                                N,
                                mode,
                                counts,
                                len(top),
                            )
                        for tailpack in optimum_packings(tail, all_ties):
                            d = len(tailpack)
                            if mode in ("C", "E"):
                                hits = [(k & pb).bit_count() for k in blocks]
                                assert sum(hits) <= (1 if mode == "C" else 2) * (m - b)
                                bonus = sum([3, 2, 0, 0][k] for k in hits)
                                assert 8 * (a + m) + 2 * c + r + d + bonus <= orig
                                # Both actual residual covers; the first also
                                # purchases all outside residual red opposites.
                                priv = union(
                                    t & N
                                    for t in q
                                    if sum(bool(t & s & N) for s in S) == 1
                                )
                                sp = union(tailpack) & N
                                rc1 = (union(t for t in q if not t & sp) & ~priv) | sp
                                for v in tailpack:
                                    t = next(t for t in q if t & v & N)
                                    rc1 |= opposite(t, v, edges) & remain & ~(blue | pb)
                                tailprivate = union(
                                    t & N
                                    for t in tailpack
                                    if sum(bool(t & s & N) for s in tail) == 1
                                )
                                rc2 = (union(q) & blue) | (
                                    union(tailpack) & ~tailprivate
                                )
                                pr = sum(
                                    sum(bool(t & v & N) for v in S) == 1 for t in q
                                )
                                hp = sum(
                                    sum(bool(t & v & N) for v in tail) == 1
                                    for t in tailpack
                                )
                                rest = [3 * c - 2 * d + hp - pr, 2 * c + 3 * d - hp]
                                baseline = 3 * (a + m) - b
                                if mode == "C":
                                    k0, k1, k2, k3 = (hits.count(j) for j in range(4))
                                    for cost in rest:
                                        assert (
                                            tau
                                            <= baseline + cost - len(marks) - k1 + k3
                                        )
                                        assert tau <= baseline + cost - len(
                                            marks
                                        ) + 5 * (nu - a - m)
                                    slack = orig - (
                                        8 * (a + m) + 2 * c + r + d + 3 * k0 + 2 * k1
                                    )
                                    assert (
                                        tau
                                        <= baseline
                                        + rest[1]
                                        - k0
                                        - 2 * (k1 + k2 + k3)
                                        + 2 * slack
                                    )
                                    # Construct pairwise disjoint witnesses actually
                                    # contributing to the score repair.
                                    taken = rc2 | pb | ob
                                    selected = 0
                                    for block, deleted, number in zip(
                                        blocks, faces, hits
                                    ):
                                        if number < 2:
                                            continue
                                        z = next(
                                            (
                                                t
                                                for t in ts
                                                if t & deleted
                                                and not t & taken
                                                and t & block != t
                                            ),
                                            0,
                                        )
                                        if z:
                                            assert not z & (
                                                union(q) | union(tailpack) | N
                                            )
                                            selected += 1
                                            taken |= z
                                    assert 2 * selected <= slack
                                    counts["score repairs"] += 1
                                else:
                                    for cost in rest:
                                        assert 2 * tau <= 2 * (
                                            baseline + cost - len(marks)
                                        ) + sum(hits)
                                for cover in (rc1, rc2):
                                    assert all(t & cover for t in S)
                                    residual_witnesses(
                                        ts,
                                        ob,
                                        blocks,
                                        faces,
                                        pp,
                                        old,
                                        cover,
                                        mode,
                                        counts,
                                        edges,
                                    )
                            counts["second-stage choices " + mode] += 1
    counts["graphs"] += 1


def main():
    ct = Counter()
    for n in range(1, 7):
        total = 0
        for graph, orbit in blue_orbits(n):
            audit(n, graph, ct)
            total += orbit
        assert total == 1 << len(geometry(n)[0])
    print("All graph orbits through order six", dict(sorted(ct.items())), flush=True)
    ct = Counter()
    rng = Random(1220304)
    for n in range(7, 11):
        for _ in range(30):
            p = rng.uniform(0.25, 0.55)
            graph = sum(1 << i for i in range(len(geometry(n)[0])) if rng.random() < p)
            audit(n, graph, ct, False)
    print("Seeded additional graphs", dict(sorted(ct.items())), flush=True)


if __name__ == "__main__":
    main()
