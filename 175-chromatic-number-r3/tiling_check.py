#!/usr/bin/env python3
"""Seven colors, all triangulated spheres with distinct colors in each closed star.
No external graph census and no bound on the number of vertices is assumed.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt


PALETTE = frozenset(range(7))
CAP, TRI, FOUR = Q(8418, 10000), Q(5513, 10000), Q(6797, 10000)


def require(test, error):
    if not test:
        raise ArithmeticError(error)


def atan_bounds(x, n=20):
    require(0 < x < 1 and n % 2 == 0, "arctangent argument")
    s = sum((-1)**k * x**(2*k+1)/(2*k+1) for k in range(n))
    return s, s + x**(2*n+1)/(2*n+1)


def area_limits():
    a, b = atan_bounds(Q(1, 5))
    c, d = atan_bounds(Q(1, 239))
    pi_low, pi_high = 16*a-4*d, 16*b-4*c
    unit = 10**12
    root3_lo = Q(isqrt(3 * unit**2), unit)
    root2_hi = Q(1 + isqrt(2 * unit**2), unit)
    require((2-root3_lo)*pi_high < CAP, "cap area")
    require(2*atan_bounds(root2_hi/5)[1] < TRI, "triangle area")
    require(2*atan_bounds(root2_hi/4)[1] < FOUR, "quadrilateral area")
    return 4*pi_low


def inspect(G, C, minimum):
    """Check links in a partial graph whose every clique triangle must be facial."""
    pending = []
    deficit = 0
    for i, adj in enumerate(G):
        if len({C[x] for x in adj | {i}}) != len(adj)+1:
            return None
        links = {x: G[x] & adj for x in adj}
        if any(len(B) > 2 for B in links.values()):
            return None
        unseen = set(adj)
        while unseen:
            stack = [unseen.pop()]
            size = 0
            closed = True
            while stack:
                x = stack.pop()
                size += 1
                B = links[x]
                if len(B) < 2:
                    require(len(B) == 1, "an edge without a triangle")
                    closed = False
                    if i < x:
                        pending.append((i, x))
                for u in B & unseen:
                    unseen.remove(u)
                    stack.append(u)
            if closed:
                if size != len(adj) or size < minimum:
                    return None
                deficit += 6-size
    if deficit > 12:
        return None
    return pending, deficit


def candidates(G, C, edge, free, allowed):
    """Possible third vertices of the unfilled triangle on the given edge."""
    i, j = edge
    for k in sorted(free - {i, j} - (G[i] & G[j])):
        if all(u in G[k] or (C[k] in allowed[u] and C[u] in allowed[k])
               for u in (i, j)):
            yield k, C[k]
    # An unused color may be renamed to the first unused integer.
    for color in sorted(allowed[i] & allowed[j]):
        if color <= max(C)+1:
            yield len(C), color


def bare_graphs(minimum, counts):
    def extend(G, C):
        counts["partial"] += 1
        status = inspect(G, C, minimum)
        if status is None:
            return
        edges, curvature = status
        if not edges:
            if curvature == 12:
                counts["closed"] += 1
                yield G, C
            return
        boundary = {i for edge in edges for i in edge}
        allowed = [PALETTE - {C[x] for x in adj | {i}} for i, adj in enumerate(G)]
        best = None
        for edge in sorted(edges):
            choices = list(candidates(G, C, edge, boundary, allowed))
            if not choices:
                return
            if best is None or len(choices) < len(best):
                first, second = edge
                best = choices
        for k, color in best:
            H = G.copy()
            if k == len(C):
                H.append(set())
            H[first] = H[first] | {k}
            H[second] = H[second] | {k}
            H[k] = H[k] | {first, second}
            yield from extend(H, C+(color,) if k == len(C) else C)

    m = minimum
    G = [set(range(1, m+1))]
    G.extend({0, 1 + (i-1) % m, 1 + (i+1) % m} for i in range(m))
    yield from extend(G, tuple(range(m+1)))


def insert(G, C, faces, counts, area):
    counts["expanded"] += 1
    n = len(G)
    counts["largest"] = max(counts["largest"], n)
    deg = Counter(map(len, G))
    bound = deg[3]*TRI + deg[4]*FOUR + (n-deg[3]-deg[4])*CAP
    require(bound < area, "insufficient area obstruction")
    counts["max area"] = max(counts["max area"], bound)
    allowed = [PALETTE - {C[x] for x in adj | {i}} for i, adj in enumerate(G)]
    for face in sorted(faces):
        a, b, c = [allowed[i] for i in face]
        # Three different vertices across its boundary edges would be
        # pairwise at graph distance <=2. They must have different labels.
        for triple in product(a & b, b & c, c & a):
            require(len(set(triple)) < 3, "attachment with three different vertices")
        for color in sorted(a & b & c):
            F = faces - {face}
            F.update((i, j, n) for i, j in combinations(face, 2))
            H = G + [set(face)]
            for i in face:
                H[i] = H[i] | {n}
            insert(H, C+(color,), F, counts, area)


def verify():
    area = area_limits()
    counts = Counter()
    for minimum in (4, 5):
        for G, C in bare_graphs(minimum, counts):
            F = {(i, j, k) for i, nb in enumerate(G) for j in nb if i < j
                 for k in nb & G[j] if j < k}
            require(len(F) == 2*len(G)-4, "face count")
            insert(G, C, F, counts, area)
    require(counts["largest"] == 16 and counts["closed"] > 0, "empty enumeration")
    print("Seven-color tiling obstruction:", counts["partial"], "partial graphs,",
          counts["closed"], "closed cases,", counts["expanded"], "with insertions,",
          "at most", counts["largest"], "vertices, area below", counts["max area"], "< 4 pi.")
    return counts


if __name__ == "__main__":
    verify()
