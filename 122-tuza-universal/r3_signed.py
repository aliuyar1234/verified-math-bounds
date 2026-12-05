"""Enumerate signed graphs and audit triple redesignation, rotation and book scores."""

from collections import Counter
from itertools import combinations, product
from r1_certificates import ids, masks, opposite, optimum_packings, union
from r1_stress import geometry, blue_orbits
from r2_gadgets import atlas


def signed_case(n, ts, red, counts, all_ties=True):
    edges = geometry(n)[0]
    graph = union(ts)
    weights = [1 + (1 + len(ts)) * bool(t & red) for t in ts]
    for pp in optimum_packings(ts, all_ties, weights):
        N = red & union(pp)
        residual = [t for t in ts if not t & (union(pp) & ~red)]
        for q in optimum_packings(residual, all_ties):
            pairs = [(next(t for t in pp if t & back & red), back) for back in q]
            singles = [t for t in pp if t not in {a for a, _ in pairs}]
            base = union(singles) | N
            tail = [t for t in residual if not t & (union(q) & ~red)]
            for q1 in optimum_packings(tail, all_ties):
                third = {t & red: t for t in q1}
                opp = [opposite(a, b, edges) & graph for a, b in pairs]
                owners = {}
                for j, f in enumerate(opp):
                    if f and not f & base:
                        owners.setdefault(f, j)
                bluefees = union(e for e in owners if not e & red)
                v = bluefees.bit_count()
                r = len(owners) - v
                full = union(a | b | third.get(a & red, 0) for a, b in pairs) | base
                U = (bluefees & ~full).bit_count()
                frames = []
                K = D = s = 0
                for a, b in pairs:
                    x = third.get(a & red)
                    if x:
                        assert (opposite(a, b, edges) & graph) not in owners
                        pages = sorted(
                            (a, b, x), key=lambda page: (page & bluefees).bit_count()
                        )
                        hits = [(page & bluefees).bit_count() for page in pages]
                        s += sum(hits)
                        K += hits[-1]
                        D += bool(hits[-1])
                        a, b = pages[:2]
                    frames.append((a, b))
                new_opp = [opposite(a, b, edges) & graph for a, b in frames]
                assert {f for f in new_opp if f and not f & base} == set(owners)
                choose = []
                for j, (a, b) in enumerate(frames):
                    spine = a & b
                    if j not in owners.values():
                        choose.append([(spine, False)])
                        continue
                    spokes = (a | b) ^ spine
                    ms = [
                        (1 << i) | (1 << k)
                        for i, k in combinations(ids(spokes), 2)
                        if set(edges[i]).isdisjoint(edges[k])
                    ]
                    choose.append(
                        [(spine | new_opp[j], False), *((pair, True) for pair in ms)]
                    )
                default = (base | union(owners)).bit_count()
                best = 0
                for config in product(*choose):
                    cover = union(singles) | union(e for e, _ in config)
                    for j, (a, b) in enumerate(frames):
                        if j in owners.values() or a & red in third or not new_opp[j]:
                            continue
                        k = a | b | new_opp[j]
                        if any(t & k == t and not t & cover for t in ts):
                            cover |= new_opp[j]
                    assert all(t & cover for t in ts)
                    best = max(best, default - cover.bit_count())
                    counts["rotation covers"] += 1
                c = len(q)
                p = c - r - v
                assert 3 * best >= v - U - 4 * (p - len(q1)) - s
                assert 3 * best >= v - U - K - 4 * p
                assert D <= K <= 2 * D and s <= 3 * K
                counts["systems"] += 1
                counts["triples"] += len(q1)
                counts["charged triple spokes"] += s
                counts["free blue"] += U
                counts["positive rotation"] += best > 0


def main():
    counts = Counter()
    for n in range(1, 7):
        ts = masks(n)
        families = set()
        labeled = 0
        for g, orbit in blue_orbits(n):
            fam = tuple(t for t in ts if t & g == t)
            reds = g
            while True:
                if all((t & reds).bit_count() <= 1 for t in fam):
                    labeled += orbit
                    families.add((fam, reds & union(fam)))
                if not reds:
                    break
                reds = (reds - 1) & g
        for fam, red in families:
            signed_case(n, fam, red, counts)
        print(
            "order",
            n,
            "admissible labeled graphs",
            labeled,
            "families",
            len(families),
            flush=True,
        )
    print("Signed census", dict(sorted(counts.items())))
    face, e = atlas(9)
    # A red triple and a source whose blue opposite occupies one of its spokes.
    graph = union([face(0, 1, i) for i in (2, 3, 4)] + [face(5, 6, i) for i in (0, 2)])
    red = e(0, 1) | e(5, 6)
    ts = [t for t in masks(9) if t & graph == t]
    sample = Counter()
    signed_case(9, ts, red, sample)
    assert sample["charged triple spokes"]
    print("Triple receiver", dict(sorted(sample.items())))


if __name__ == "__main__":
    main()
