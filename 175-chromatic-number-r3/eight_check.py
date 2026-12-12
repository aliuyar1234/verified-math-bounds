#!/usr/bin/env python3
"""All-integer replay for eight closed colors on the two-sphere."""
from fractions import Fraction as Q
from itertools import permutations, product, combinations
from math import gcd, prod


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[i - 2] * b[i - 1] - a[i - 1] * b[i - 2] for i in range(3))


def rotations(x):
    for p in permutations(range(3)):
        parity = (-1) ** sum(p[i] > p[j] for i, j in combinations(range(3), 2))
        for s in product([-1, 1], repeat=3):
            if prod(s) == parity:
                yield tuple(x[j] * i for i, j in zip(s, p))


def verify():
    a = (4, 7, -13)
    sites = list(rotations(a))
    triples = [frozenset(t) for t in zip(*(rotations(a[i:] + a[:i]) for i in range(3)))]
    if (len(set(sites)) != 24 or len(set(triples)) != 8
            or set.union(*(set(t) for t in triples)) != set(sites)):
        raise ValueError("orbit")
    normals = [sub(a, p) for p in sites if p != a]
    vertices = set()
    for b, c in combinations(normals, 2):
        v = cross(b, c)
        g = gcd(*v)
        if g:
            for d in (g, -g):
                u = tuple(x // d for x in v)
                if all(dot(n, u) >= 0 for n in normals):
                    vertices.add(u)
    if vertices != {(-3, 11, -15), (0, 0, -1), (1, 1, -1), (3, 15, -11), (11, 3, -15)}:
        raise ValueError("wrong cone")
    for v, w in combinations(vertices, 2):
        if dot(v, w) <= 0 or 3 * dot(v, w)**2 < dot(v, v) * dot(w, w):
            raise ValueError("diameter")
    for v in vertices:
        for i in (1, 2):
            n = sub(a, a[i:] + a[:i])
            if dot(v, n) <= 0 or 4 * 123895 * dot(v, n)**2 < 159048 * dot(v, v) * dot(n, n):
                raise ValueError("separation")
    if not ((1 - Q(23, 25)**2 / 2)**2 < Q(1, 3)
            and Q(1133, 1000)**2 < Q(159048, 123895)):
        raise ValueError("rational endpoints")
    print("Eight closed sphere colors avoid all chord lengths in [23/25, 1133/1000].")


if __name__ == "__main__":
    verify()
