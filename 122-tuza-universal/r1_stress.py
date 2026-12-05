"""Reproducible, exact triangle-family packing and transversal experiments."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from random import Random


@cache
def geometry(order):
    edges = list(combinations(range(order), 2))
    index = {edge: i for i, edge in enumerate(edges)}
    triangles = tuple(
        tuple(index[e] for e in combinations(v, 2))
        for v in combinations(range(order), 3)
    )
    return edges, triangles


def family(order, colors):
    # 0 absent, 1 blue, 2 red
    _, triangles = geometry(order)
    return tuple(t for t in triangles if sorted(colors[i] for i in t) == [1, 1, 2])


def optima(triangles):
    if not triangles:
        return 0, 0
    incidence = {}
    for i, tri in enumerate(triangles):
        for edge in tri:
            incidence[edge] = incidence.get(edge, 0) | 1 << i
    rows = [tuple(incidence[e] for e in t) for t in triangles]
    conflicts = [a | b | c for a, b, c in rows]

    @cache
    def solve(active, packing):
        if not active:
            return 0
        i = (active & -active).bit_length() - 1
        # Splitting on the first remaining triangle for
        # packing, or on its three covering edges, enumerates all possibilities.
        if packing:
            return max(
                1 + solve(active & ~conflicts[i], True), solve(active ^ (1 << i), True)
            )
        return 1 + min(solve(active & ~s, False) for s in rows[i])

    full = (1 << len(rows)) - 1
    result = solve(full, True), solve(full, False)
    solve.cache_clear()
    return result


@cache
def mask_optima(n, mask):
    triangles = geometry(n)[1]
    return optima(tuple(t for i, t in enumerate(triangles) if mask >> i & 1))


def blue_orbits(n):
    edges = geometry(n)[0]
    index = {e: i for i, e in enumerate(edges)}
    maps = [
        tuple(1 << index[tuple(sorted((p[u], p[v])))] for u, v in edges)
        for p in permutations(range(n))
    ]
    limit = 1 << len(edges)
    seen = bytearray(limit)
    for blue in range(limit):
        if seen[blue]:
            continue
        source = min((blue, (limit - 1) ^ blue), key=int.bit_count)
        complement = 0 if source == blue else limit - 1
        chosen = [i for i in range(len(edges)) if source >> i & 1]
        images = {sum(mapping[i] for i in chosen) ^ complement for mapping in maps}
        for image in images:
            seen[image] = 1
        yield blue, len(images)


def census(n, complete, use_orbits=False):
    edges, triangles = geometry(n)
    # First fix the blue graph. A nonblue edge, when present in red,
    # contributes exactly the triangles having it as the unique nonblue edge.
    hist = Counter()
    representatives = (
        blue_orbits(n) if use_orbits else ((b, 1) for b in range(1 << len(edges)))
    )
    for blue, orbit_size in representatives:
        missing = [i for i in range(len(edges)) if not (blue >> i & 1)]
        pages = {i: 0 for i in missing}
        for j, t in enumerate(triangles):
            off = [i for i in t if i in pages]
            if len(off) == 1:
                pages[off[0]] |= 1 << j
        if complete:
            mask = 0
            for value in pages.values():
                mask |= value
            hist[mask_optima(n, mask)] += orbit_size
        else:
            masks = [0]
            for value in pages.values():
                if value:
                    masks.extend([m | value for m in masks])
            mult = 1 << sum(v == 0 for v in pages.values())
            for mask in masks:
                hist[mask_optima(n, mask)] += orbit_size * mult
    assert sum(hist.values()) == (2 if complete else 3) ** len(edges)
    return hist


def response(hist):
    high = max((Fraction(t, p) for (p, t) in hist if p), default=0)
    return (
        sum(hist.values()),
        high,
        sum(count for (p, t), count in hist.items() if p and Fraction(t, p) == high),
    )


def specified(n, edges, red):
    return [2 if edge in red else int(edge in edges) for edge in geometry(n)[0]]


def structured():
    for n in (4, 5, 6):
        edges = set(geometry(n)[0])
        yield (
            f"K{n} red matching",
            n,
            specified(n, edges, {(i, i + 1) for i in range(0, n - 1, 2)}),
        )
    edges = {(0, 1)} | {(u, z) for u in (0, 1) for z in range(2, 12)}
    yield "10-page book", 12, specified(12, edges, {(0, 1)})
    for rim in (5, 10, 11):
        red = {tuple(sorted((i, (i + 1) % rim))) for i in range(rim)}
        yield (
            f"wheel rim {rim}",
            rim + 1,
            specified(rim + 1, red | {(i, rim) for i in range(rim)}, red),
        )
    for x, y in ((4, 6), (6, 6)):
        cross = {(i, j) for i in range(x) for j in range(x, x + y)}
        rim = {tuple(sorted((i, (i + 1) % x))) for i in range(x)}
        yield f"triangulated K{x},{y}", x + y, specified(x + y, cross | rim, rim)
    # Blow up the four vertices of a K4 (red opposite pair).
    for sizes in ((2, 2, 2, 2), (1, 2, 3, 3), (1, 1, 5, 5)):
        part = [i for i, s in enumerate(sizes) for _ in range(s)]
        yield (
            f"K4 blowup {sizes}",
            len(part),
            [
                0
                if part[i] == part[j]
                else 2
                if {part[i], part[j]} in ({0, 1}, {2, 3})
                else 1
                for i, j in geometry(len(part))[0]
            ],
        )


def research(samples, seed):
    rng = Random(seed)
    for name, n, colors in structured():
        f = family(n, colors)
        p, t = optima(f)
        print(f"{name}: triangles={len(f)} nu={p} tau={t}")
    for n in range(6, 13):
        hist = Counter()
        for _ in range(samples):
            density = rng.uniform(0.25, 0.82)
            red_share = rng.uniform(0.16, 0.65)
            colors = [
                0 if rng.random() > density else 1 + (rng.random() < red_share)
                for _ in geometry(n)[0]
            ]
            hist[optima(family(n, colors))] += 1
        print(f"random n={n}: samples, maximum, maximizers = {response(hist)}")
    n = 12
    scores = Counter()
    for restart in range(12):
        if restart % 2:
            colors = [rng.randrange(3) for _ in geometry(n)[0]]
        else:
            colors = [
                0
                if i // 4 != j // 4
                else 2
                if (i % 4, j % 4) in ((0, 1), (2, 3))
                else 1
                for i, j in geometry(n)[0]
            ]
        current = Fraction(0)
        for _ in range(60):
            proposal = colors.copy()
            pos = rng.randrange(len(colors))
            proposal[pos] = (proposal[pos] + rng.choice((1, 2))) % 3
            p, t = optima(family(n, proposal))
            scores[p, t] += 1
            q = Fraction(t, p) if p else Fraction(0)
            if q >= current or rng.random() < 0.04:
                current, colors = q, proposal
    print(f"evolved n=12: evaluated, maximum, maximizers = {response(scores)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=128)
    parser.add_argument("--seed", type=int, default=20261204)
    parser.add_argument(
        "--six-all",
        action="store_true",
        help="include all three-state graphs on six vertices",
    )
    parser.add_argument(
        "--seven-all",
        action="store_true",
        help="also classify every seven-vertex input by blue-graph orbits",
    )
    args = parser.parse_args()
    for n in (3, 4, 5, 6, 7) if args.seven_all else (3, 4, 5, 6):
        for complete in (False, True):
            if n == 6 and not complete and not (args.six_all or args.seven_all):
                continue
            h = census(n, complete, use_orbits=n == 7)
            print(
                f"census n={n} complete={complete}: cases, maximum, maximizers = {response(h)}",
                flush=True,
            )
    research(args.samples, args.seed)


if __name__ == "__main__":
    main()
