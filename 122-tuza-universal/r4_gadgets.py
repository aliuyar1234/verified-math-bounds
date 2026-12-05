"""Nonvacuous tests for the two exceptional local configurations."""

from collections import Counter
from itertools import combinations
from r1_certificates import ids, masks, opposite, optimum_packings, union
from r2_gadgets import atlas
from r4_stress import audit


def remote_pair():
    face, e = atlas(7)
    singles = [face(0, 2, 3), face(1, 2, 4)]
    pair = [face(5, 6, i) for i in (3, 4)]
    danger = face(0, 1, 2)
    spares = [face(2, i, j) for i in (3, 4) for j in (5, 6)]
    rs = e(0, 1) | e(2, 3) | e(2, 4) | e(5, 6)
    graph = union(singles + pair + spares + [danger])
    ts = [t for t in masks(7) if t & graph == t]
    pp = singles + pair[:1]
    score = [1 + (1 + len(ts)) * bool(t & rs) for t in ts]
    opt = next(optimum_packings(ts, False, score))
    assert (sum(bool(t & rs) for t in opt), len(opt)) == (3, 3)
    residual = [t for t in ts if not t & (union(pp) & ~rs)]
    assert len(next(optimum_packings(residual, False))) == 1
    counts = Counter()
    cls, _, _ = audit(7, graph, rs, pp, pair[1:], counts)
    assert list(cls.values()).count("Z") == 2
    cross = union(e(i, j) for i in (0, 1) for j in range(2, 7))
    dropped = e(0, 2) | e(1, 2)
    paid = (
        ((graph & ~rs) & ~cross)
        | (union(singles) & ~rs & ~dropped)
        | (union(pp) & rs & ~cross)
    )
    assert not paid & danger
    print("Absent-opposite anchor with one genuine conflicting pair", dict(counts))


def marked_charge():
    face, e = atlas(7)
    block = union(face(*v) for v in combinations(range(4), 3))
    front, back = face(4, 5, 1), face(4, 5, 2)
    fee = e(1, 2)
    for third in (False, True):
        graph = block | front | back | (face(4, 5, 6) if third else 0)
        ts = [t for t in masks(7) if t & graph == t]
        red = e(4, 5)
        score = [1 + (1 + len(ts)) * bool(t & red) for t in ts]
        best = next(optimum_packings(ts, False, score))
        assert len(best) == 2 + int(third) and sum(bool(t & red) for t in best) == 1
        if not third:
            old = face(0, 1, 2) | red
            new = e(0, 1) | e(2, 3) | red
            assert all(t & old for t in ts)
            assert not new & face(4, 1, 2) and all(t & (new | fee) for t in ts)
        else:
            witness = [face(4, 5, 6), face(4, 1, 2), face(0, 1, 3)]
            assert union(witness).bit_count() == 9
    print(
        "Marked opposite needs one private purchase; a third page increases packing size"
    )


def first_stage():
    from r1_stress import geometry, blue_orbits
    from r2_stress import book_systems, rotate, cuts

    stats = Counter()

    def check(n, graph, sing, frames, marked_ids, triples, marked):
        ts = [t for t in masks(n) if t & graph == t]
        edges = geometry(n)[0]
        spines = union(a & b for a, b in frames)
        owners = {}
        for j in sorted(range(len(frames)), key=lambda k: k not in marked_ids):
            f = opposite(*frames[j], edges) & graph
            if f and not f & (spines | union(sing)):
                owners.setdefault(f, j)
        reps = set(owners.values())
        arc_edges = union(owners)
        plain = [i for i in range(len(frames)) if i not in marked_ids]
        ordered = list(frames)
        clean = supported = 0
        clean_mask = 0
        children = set()
        for i in plain:
            a, b = frames[i]
            if (
                i not in reps
                and i not in triples
                and (a & arc_edges).bit_count() > (b & arc_edges).bit_count()
            ):
                a, b = b, a
                ordered[i] = (a, b)
            if i in triples:
                continue
            for page in (a, b):
                hits = [f for f in owners if f & page]
                if len(hits) == 2:
                    children.update(owners[f] for f in hits)
                    if i not in reps:
                        supported += 2
                if page == b and hits:
                    leg = b ^ (a & b)
                    clean_mask |= leg if len(hits) == 2 else leg ^ hits[0]
                    if i not in reps and len(hits) == 1:
                        clean += 1
        p, g, F = rotate(ts, graph, edges, sing, ordered, marked_ids, stats, triples)
        assert (
            len(frames) - p - F
            <= 3 * g + 2 * (p - len(triples)) + 2 * clean + supported
        )
        backs = union(ordered[i][1] for i in plain)
        old = union(sing) | union(ordered[i][0] for i in plain)
        free = clean_mask | union(ordered[i][1] for i in children)
        req = {}
        for i in plain:
            if i in triples:
                continue
            a, b = ordered[i]
            for j in ids(b & ~a):
                e = 1 << j
                req[e] = [
                    t & old
                    for t in ts
                    if not t & marked and t & backs == e and (t & old).bit_count() == 1
                ]
        for cross in cuts(n):
            ordinary = union(
                e for e, rs in req.items() if all(not f & cross for f in rs)
            )
            bought = ((old | marked | backs) & ~cross) | (backs & ~(free | ordinary))
            assert all(t & bought for t in ts if t & backs)
            stats["joint cuts"] += 1
        stats["systems"] += 1
        stats["supported"] += supported
        stats["one clean"] += clean

    for n in range(1, 7):
        for graph, _ in blue_orbits(n):
            ts = [t for t in masks(n) if t & graph == t]
            _, tops = book_systems(ts, graph, geometry(n)[0], True)
            for top in tops:
                books = [b for b in top if len(b) > 1]
                check(
                    n,
                    graph,
                    [b[0] for b in top if len(b) == 1],
                    [(b[0], b[1]) for b in books],
                    {i for i, b in enumerate(books) if len(b) == 4},
                    {i for i, b in enumerate(books) if len(b) == 3},
                    union(union(b) for b in books if len(b) == 4),
                )
    for spokes in [((0, 2), (0, 3)), ((0, 2), (1, 2), (0, 3), (1, 3))]:
        n = 4 + 2 * len(spokes)
        face, _ = atlas(n)
        frames = [(face(0, 1, 2), face(0, 1, 3))]
        for i, (u, v) in enumerate(spokes):
            a = 4 + 2 * i
            frames.append((face(a, a + 1, u), face(a, a + 1, v)))
        graph = union(a | b for a, b in frames)
        check(n, graph, [], frames, set(), set(), 0)
    assert stats["supported"] and stats["one clean"]
    print("Functional count and simultaneous back deletion", dict(stats))


if __name__ == "__main__":
    remote_pair()
    marked_charge()
    first_stage()
