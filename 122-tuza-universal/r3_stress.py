"""Check the first-stage cut exchange inside the complete Round 2 census."""

from collections import Counter
from itertools import permutations, product
from random import Random

from r1_certificates import ids, masks, opposite, union
from r1_stress import blue_orbits, geometry
from r2_stress import book_systems, cuts


def safe_pages(ordinary, singles, marks, thirds, graph, edges):
    marked = union(union(book) for book in marks)
    owned = {}
    base = union(singles) | union(first & second for first, second in ordinary) | marked
    for i, (first, second) in enumerate(ordinary):
        f = opposite(first, second, edges) & graph
        if f and not (base & f):
            owned.setdefault(f, i)
    good = set()
    clean = 0
    for j, (first, second) in enumerate(ordinary):
        if j in thirds:
            continue
        spine = first & second
        for page in (first, second):
            legs = page ^ spine
            incoming = [e for e in owned if e & legs]
            if len(incoming) == 2:
                good.update(owned[e] for e in incoming)
            if page == second:
                for k in ids(legs):
                    if any(e != 1 << k for e in incoming):
                        clean |= 1 << k
    return good, clean


def check(n, graph, counts, all_ties):
    edges = geometry(n)[0]
    ts = [t for t in masks(n) if t & graph == t]
    _, tops = book_systems(ts, graph, edges, all_ties)
    for books in tops:
        singles = [b[0] for b in books if len(b) == 1]
        marks = [b for b in books if len(b) == 4]
        block = union(union(b) for b in marks)
        mult = [b for b in books if len(b) in (2, 3)]
        for choice in product(*(permutations(b) if all_ties else [b] for b in mult)):
            ordinary = [(b[0], b[1]) for b in choice]
            thirds = {j for j, b in enumerate(choice) if len(b) == 3}
            good, clean = safe_pages(ordinary, singles, marks, thirds, graph, edges)
            blue = union(singles) | union(f for f, b in ordinary)
            backs = union(b for f, b in ordinary)
            free = clean | union(ordinary[i][1] for i in good)
            compare_cut(n, ts, blue, backs, block, free, counts)
            counts["orientations"] += 1
            counts["supported_children"] += len(good)
            counts["clean_legs"] += clean.bit_count()
    counts["graphs"] += 1


def compare_cut(n, ts, blue, backs, block, free, counts):
    for cross in cuts(n):
        purchase = (blue | backs | block) & ~cross | backs & ~free
        for z in ts:
            if z & backs and not z & purchase:
                raise AssertionError((n, z, blue, backs, block, free, cross))
        counts["cuts"] += 1


def main():
    ct = Counter()
    for n in range(1, 7):
        total = 0
        for graph, orbit in blue_orbits(n):
            check(n, graph, ct, True)
            total += orbit
        assert total == 1 << len(geometry(n)[0])
    print("All uncolored graphs through order six", dict(sorted(ct.items())))
    rng = Random(1220301)
    ct = Counter()
    for n in range(7, 11):
        for _ in range(35):
            density = rng.uniform(0.25, 0.6)
            graph = sum(
                1 << i for i in range(len(geometry(n)[0])) if rng.random() < density
            )
            check(n, graph, ct, False)
    print("Additional graphs", dict(sorted(ct.items())))


if __name__ == "__main__":
    main()
