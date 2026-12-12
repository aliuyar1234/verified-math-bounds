#!/usr/bin/env python3
"""Finite arithmetic for the three-color path transport and equatorial band."""
from fractions import Fraction as Q
from itertools import permutations, product


def sigma(x, y):
    if x == y:
        raise ValueError("not a proper chord")
    return (y - x) % 3


def verify():
    labels = range(3)
    for x, y, z in product(labels, repeat=3):
        if y in (x, z):
            continue
        change = sigma(y, z) - sigma(y, x)
        if change not in (-1, 0, 1) or (change + x - z) % 3:
            raise ValueError("arc change")
        if change != sigma(x, y) - sigma(z, y):
            raise ValueError("first endpoint motion")
        if not (sigma(y, x) - sigma(x, y)) % 2:
            raise ValueError("edge exchange")
    for x, y, z in permutations(labels):
        lift = {x: 0, y: sigma(y, x) - sigma(x, y), z: sigma(z, x) - sigma(x, z)}
        # For a path through x, these are the two signed steps from x.
        for u, v, anchor in [(x, y, z), (x, z, y), (y, x, z), (z, x, y)]:
            if sigma(anchor, v) - sigma(anchor, u) != lift[v] - lift[u]:
                raise ValueError("tree lift")
    lo, hi = Q(3, 4), Q(4, 5)
    cubic = lambda t: 4 * t**3 - 3 * t + Q(1, 2)
    if not (cubic(lo) < 0 < cubic(hi) and (hi - Q(1, 2)) / (1 + hi) == Q(1, 6)
            and 2 * hi**2 - 1 == Q(7, 25) < Q(1, 2) - Q(1, 6)):
        raise ValueError("band constants")
    print("Three-color path increments and the sharp band threshold comparisons passed.")


if __name__ == "__main__":
    verify()
