"""Check tight local score exchanges, the tidy cover and the back-page deletion."""

from collections import Counter
from itertools import combinations
from r1_certificates import masks, optimum_packings, union
from r1_stress import geometry
from r2_gadgets import atlas
from r3_stress import compare_cut, safe_pages


def stars():
    tested = Counter()
    for degree in (2, 3, 4):
        for kind in ("absent", "single", "duplicate", "spine"):
            face, e = atlas(16)
            frames = [(face(0, 1, 2), face(0, 1, 3))]
            single = []
            extra = 0
            if kind == "single":
                single.append(face(2, 3, 15))
            elif kind == "duplicate":
                frames.append((face(14, 15, 2), face(14, 15, 3)))
                extra = e(2, 3)
            elif kind == "spine":
                frames.append((face(2, 3, 14), face(2, 3, 15)))
                extra = e(14, 15)
            for i, (u, v) in enumerate([(0, 2), (1, 2), (0, 3), (1, 3)][:degree]):
                j = 4 + 2 * i
                frames.append((face(j, j + 1, u), face(j, j + 1, v)))
            graph = union(single) | union(union(f) for f in frames) | extra
            ts = [z for z in masks(16) if z & graph == z]
            good, clean = safe_pages(frames, single, [], set(), graph, geometry(16)[0])
            assert len(good) >= 2
            blue = union(single) | union(a for a, b in frames)
            backs = union(b for a, b in frames)
            # In the duplicate version, edge 23 can mark a book without
            # meeting another support. It is an intentional negative control.
            if kind == "duplicate":
                assert not e(2, 3) & union(union(f) for f in frames)
                if degree >= 3:
                    try:
                        compare_cut(
                            16,
                            ts,
                            blue,
                            backs,
                            0,
                            clean | union(frames[i][1] for i in good),
                            Counter(),
                        )
                    except AssertionError:
                        tested["nonoptimal negative controls"] += 1
                    else:
                        raise AssertionError("missing negative control")
                continue
            compare_cut(
                16,
                ts,
                blue,
                backs,
                0,
                clean | union(frames[i][1] for i in good),
                tested,
            )
            tested["graphs"] += 1
            tested["good children"] += len(good)
    print("Structured first-stage stars", dict(tested))


def mark_demotions():
    v = set(range(4))
    edges = list(combinations(v, 2))
    matchings = [{e, tuple(sorted(v - set(e)))} for e in edges]
    hits = Counter()
    for mask in range(64):
        used = {e for i, e in enumerate(edges) if mask >> i & 1}
        # A face opposite z releases exactly the three edges incident to z.
        freed = max(sum(z in e for e in used) for z in v)
        if freed >= 2:
            assert -2 + freed >= 0 and -1 + freed > 0
            hits["demotion improves score or marked tie"] += 1
        else:
            assert any(used <= pair for pair in matchings)
            hits["fits perfect matching"] += 1
    print("Four-vertex demand sets", dict(hits))


def triples():
    from itertools import product

    count = 0
    for used in product((False, True), repeat=6):
        s = sum(used)
        k = max(sum(used[i : i + 2]) for i in (0, 2, 4))
        busy = int(s > 0)
        assert s <= 3 * k and busy <= k <= 2 * busy and s - k <= 4
        count += 1
    print("Triple-spoke patterns", count)


def lifting():
    from r1_stress import optima
    from r1_certificates import ids

    for hit, common in ((2, True), (3, False)):
        face, e = atlas(12)
        core = union(face(*v) for v in combinations(range(4), 3))
        hits = [face(0, j, 4 + j) for j in range(1, hit + 1)]
        outside = [
            face(u, v, 8 if common else 8 + i)
            for i, (u, v) in enumerate(combinations((1, 2, 3), 2))
        ]
        graph = core | union(hits) | union(outside)
        ts = [t for t in masks(12) if t & graph == t]
        best = max(
            len(next(optimum_packings([t for t in ts if not t & f], False)))
            for f in ts
            if f & core == f
        )
        assert best == hit
        nu = len(next(optimum_packings(ts, False)))
        uncovered = [t for t in ts if not t & union(hits)]
        local = optima(tuple(tuple(ids(t)) for t in uncovered))[1]
        assert local == (2 if common else 3)
        if not common:
            assert nu - (1 + hit) == 2
        print(
            "Marked lift",
            hit,
            "bought spokes; core packing",
            best,
            "global slack",
            nu - 1 - hit,
            "extra covering edges",
            local,
        )


if __name__ == "__main__":
    mark_demotions()
    triples()
    stars()
    lifting()
