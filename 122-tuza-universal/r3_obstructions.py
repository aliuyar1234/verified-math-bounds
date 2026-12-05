"""Refine the two-list obstruction screen by enforcing the colors of all blockers."""

from itertools import product

from r2_obstructions import shapes, triangle, edge, valid


def blocks_all(shape):
    a, b, red, blue, front, left, right = shape
    cells = [(p, q) for p in left for q in right if not p & q]
    if not cells:
        return True
    new = 1 + max(max(e) for e in red | blue)
    frames = set()
    for p, q in cells:
        for i, j in product(p, q):
            for (u, x), (v, y) in product((i, i[::-1]), (j, j[::-1])):
                if x == y:
                    continue
                if u == v:
                    for w in range(new + 1):
                        if w not in (u, x, y):
                            frames.add((edge(u, w), edge(x, y)))
                elif len({u, v, x, y}) == 4:
                    frames.add((edge(u, v), edge(x, y)))
    candidates = []
    for spine, tips in sorted(frames):
        if spine in red or tips in (a, b):
            continue
        p = triangle(*spine, tips[0]) - {spine}
        q = triangle(*spine, tips[1]) - {spine}
        spokes = p | q
        support = spokes | {spine}
        if support & front or spine in blue or red & spokes:
            continue
        hits = sum(
            1 << j
            for j, (s, t) in enumerate(cells)
            if (s & p and t & q) or (s & q and t & p)
        )
        if not hits:
            continue

        def private(e):
            return (e[0], new + len(candidates)) if e[1] == new else e

        candidates.append(
            (
                hits,
                frozenset(map(private, support)),
                private(spine),
                frozenset(map(private, spokes)),
            )
        )
    by = [
        [i for i, (hits, *_) in enumerate(candidates) if hits >> j & 1]
        for j in range(len(cells))
    ]

    def visit(need, used, rs, bs):
        if not need:
            return True
        options = min(
            (
                [i for i in by[j] if not candidates[i][1] & used]
                for j in range(len(cells))
                if need >> j & 1
            ),
            key=len,
        )
        for i in options:
            hits, supp, sp, bl = candidates[i]
            if valid(rs | {sp}, bs | bl) and visit(
                need & ~hits, used | supp, rs | {sp}, bs | bl
            ):
                return True
        return False

    return visit((1 << len(cells)) - 1, set(), red, blue)


def hub(k):
    from itertools import combinations
    from r1_certificates import masks, optimum_packings, union
    from r2_gadgets import atlas

    face, e = atlas(2 * k + 4)
    center, s, t, d = 0, 1, 2, 3
    spine = [4 + 2 * i for i in range(k)]
    tip = [v + 1 for v in spine]
    front = [face(center, v, w) for v, w in zip(spine, tip)]
    blocker = [face(center, d, q) for q in (s, t)]
    spares = [[face(center, v, q) for q in (s, t)] for v in spine]
    danger = [
        face(center, tip[i], tip[j])
        for i in range(k)
        for j in range(k)
        if i < k // 2 <= j
    ]
    red = (
        e(center, d)
        | union(e(center, v) for v in spine)
        | union(z & ~union(front) for z in danger)
    )
    graph = union(front + blocker + danger) | union(union(pair) for pair in spares)
    ts = [z for z in masks(2 * k + 4) if z & graph == z]
    assert all((z & red).bit_count() == 1 for z in ts)
    assert len(next(optimum_packings(ts, False))) == k + 1
    for i, j in combinations(range(k), 2):
        for p, q in product(spares[i], spares[j]):
            assert p & q or all((p | q) & page for page in blocker)
    # Dropping the hub leg from both endpoints of any cross-part pair misses
    # their outside-red triangle; the other two single legs are disjoint.
    assert all(not z & union(e(v, w) for v, w in zip(spine, tip)) for z in danger)
    return len(danger)


if __name__ == "__main__":
    for s, t, expected in [(2, 2, (21, 11)), (2, 3, (22, 1)), (3, 3, (43, 0))]:
        vals = [blocks_all(s0) for s0 in shapes(s, t)]
        assert (len(vals), sum(vals)) == expected
        print(
            "lists",
            s,
            t,
            "shapes",
            len(vals),
            "admit mutually color-consistent blockers",
            sum(vals),
        )
    for k in (2, 3, 4, 5, 6):
        print(
            "hub singles",
            k,
            "simultaneous outside-red triangles",
            hub(k),
            "maximum packing",
            k + 1,
        )
