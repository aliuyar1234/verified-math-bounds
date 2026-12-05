"""Verify the leg rule on all at-most-one-red graph inputs through six vertices."""

from collections import Counter
from itertools import product
from r1_stress import geometry, blue_orbits
from r1_certificates import masks, opposite, optimum_packings, union
from r2_gadgets import atlas


def check(n, one, red, counts):
    for B in optimum_packings(one):
        rr = union(B) & red
        choices = [
            [None]
            + [t for t in one if t & red == front & red and t & (union(B) & ~red) == 0]
            for front in B
        ]
        for backs in product(*choices):
            picked = [b for b in backs if b]
            if union(picked).bit_count() != 3 * len(picked):
                continue
            books = [(t, u) for t, u in zip(B, backs) if u]
            W = union(t for t, u in zip(B, backs) if not u) & ~red
            rich = 0
            helps = 0
            for t, u in zip(B, backs):
                if u:
                    continue
                alts = [s for s in one if s & red == t & red and not s & W]
                good = [
                    s
                    for s in alts
                    if all(
                        not (s & left_page and s & right_page)
                        for left_page, right_page in books
                    )
                ]
                h = sum(
                    opposite(left_page, right_page, geometry(n)[0]) == t & red
                    for left_page, right_page in books
                )
                helps += h
                assert len(alts) - len(good) <= 2 * h
                if len(good) >= 3:
                    rich |= t & ~red
                    counts["rich_occurrences"] += 1
                    counts["rich_with_helper"] += bool(h)
            for s in one:
                assert s & rr or not s & W or s & (W & ~rich)
            counts["helper_books"] += helps
            counts["tested_book_choices"] += 1


def main():
    total = Counter()
    for n in range(1, 7):
        ts = masks(n)
        families = set()
        labeled = 0
        for g, orbit in blue_orbits(n):
            tris = [t for t in ts if t & g == t]
            red = g
            while True:
                if all((t & red).bit_count() <= 1 for t in tris):
                    labeled += orbit
                    ones = tuple(t for t in tris if t & red)
                    families.add((ones, red & union(ones)))
                if not red:
                    break
                red = (red - 1) & g
        for ones, red in families:
            check(n, ones, red, total)
        print(
            "signed order",
            n,
            "admissible labeled inputs",
            labeled,
            "distinct test families",
            len(families),
            flush=True,
        )
    print("signed census", dict(sorted(total.items())))
    face, e = atlas(8)
    red = e(0, 1) | e(3, 4)
    g = union(
        [face(0, 1, j) for j in (2, 3, 4, 5, 6, 7)] + [face(3, 4, 0), face(3, 4, 1)]
    )
    tris = [t for t in masks(8) if t & g == t]
    assert all((t & red).bit_count() == 1 for t in tris)
    spec = Counter()
    check(8, tuple(tris), red, spec)
    assert spec["rich_with_helper"]
    print("helped rich single", dict(sorted(spec.items())))


if __name__ == "__main__":
    main()
