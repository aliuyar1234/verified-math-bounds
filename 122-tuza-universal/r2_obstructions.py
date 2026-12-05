"""Finite two-single obstruction search for simultaneous blue-leg deletion."""

from itertools import combinations, product


def edge(u, v):
    return tuple(sorted((u, v)))


def triangle(u, v, w):
    return frozenset([edge(u, v), edge(u, w), edge(v, w)])


def tipsets(base, exclude, count):
    allowed = sorted(set(range(base)) - set(exclude))
    for k in range(min(count, len(allowed)) + 1):
        for chosen in combinations(allowed, k):
            yield chosen + tuple(range(base, base + count - k))


def valid(red, blue):
    if red & blue:
        return False
    edges = red | blue
    for a, b in red:
        for x, y in red:
            if (
                x == a
                and edge(b, y) in edges
                or x == b
                and edge(a, y) in edges
                or y == a
                and edge(b, x) in edges
                or y == b
                and edge(a, x) in edges
            ):
                return False
    return True


def shapes(s, t):
    danger = triangle(0, 1, 2)
    zd = edge(0, 1)
    for q in (3, 4):
        T = triangle(0, 2, 3)
        U = triangle(1, 2, q)
        if T & U:
            continue
        for e, f in product(T - {edge(0, 2)}, U - {edge(1, 2)}):
            W = (T - {e}) | (U - {f})
            forbidden = T | U
            r0 = frozenset([e, f, zd])
            b0 = W | (danger - {zd})
            if not valid(r0, b0):
                continue
            base = q + 1
            for A in tipsets(base, e, s):
                pages = tuple(triangle(*e, z) - {e} for z in A)
                blue = b0.union(*pages)
                if any(P & W for P in pages) or not valid(r0, blue):
                    continue
                for B in tipsets(max(base, max(A) + 1), f, t):
                    qq = tuple(triangle(*f, z) - {f} for z in B)
                    bb = blue.union(*qq)
                    if any(P & W for P in qq) or not valid(r0, bb):
                        continue
                    yield e, f, r0, bb, forbidden, pages, qq


def obstruct(shape, independent=False):
    e, f, red, blue, front, P, Q = shape
    pairs = [(p, q) for p in P for q in Q if not p & q]
    if not pairs:
        return []
    vertices = 1 + max(max(x) for x in red | blue)
    candidates = []
    # Construct every blocker from a pair it blocks.
    frames = set()
    for p, q in pairs:
        for a, b in product(p, q):
            for (u, x), (v, y) in product((a, a[::-1]), (b, b[::-1])):
                if x == y:
                    continue
                if u == v:
                    for w in range(vertices + 1):
                        if w not in (u, x, y):
                            frames.add((edge(u, w), edge(x, y)))
                elif len({u, v, x, y}) == 4:
                    frames.add((edge(u, v), edge(x, y)))
    for spine, tips in sorted(frames):
        if tips in (e, f):
            continue
        u, v = spine
        x, y = tips
        left_page = triangle(u, v, x) - {spine}
        right_page = triangle(u, v, y) - {spine}
        support = left_page | right_page | {spine}
        if support & front or spine in blue or red & (left_page | right_page):
            continue
        hits = sum(
            1 << i
            for i, (p, q) in enumerate(pairs)
            if p & left_page and q & right_page or p & right_page and q & left_page
        )
        if hits:
            # Give an unspecified fourth vertex its own fresh name.
            def fresh(h):
                a, b = h
                return (a, vertices + len(candidates)) if b == vertices else h

            candidates.append(
                (
                    hits,
                    frozenset(map(fresh, support)),
                    fresh(spine),
                    frozenset(map(fresh, left_page | right_page)),
                )
            )
    by = [
        [i for i, o in enumerate(candidates) if o[0] >> j & 1]
        for j in range(len(pairs))
    ]
    if independent:
        from scipy.optimize import Bounds, LinearConstraint, milp
        import numpy as np

        es = sorted(set().union(*(o[1] for o in candidates)))
        incidence = [[int(e in o[1]) for o in candidates] for e in es]
        coverage = [[-int(i in group) for i in range(len(candidates))] for group in by]
        mat = incidence + coverage
        if not candidates or any(not group for group in by):
            return None
        m = len(candidates)
        ans = milp(
            np.zeros(m),
            integrality=np.ones(m),
            bounds=Bounds(np.zeros(m), np.ones(m)),
            constraints=LinearConstraint(
                mat, [-np.inf] * len(mat), [1] * len(es) + [-1] * len(by)
            ),
        )
        assert ans.status in (0, 2)
        return [] if ans.status == 0 else None

    def search(needed, used):
        if not needed:
            return []
        ways = min(
            (
                [i for i in by[j] if not candidates[i][1] & used]
                for j in range(len(pairs))
                if needed >> j & 1
            ),
            key=len,
        )
        for i in ways:
            hits, supp, sp, bl = candidates[i]
            found = search(needed & ~hits, used | supp)
            if found is not None:
                return [i] + found
        return None

    sol = search((1 << len(pairs)) - 1, set())
    if sol is not None:
        return [candidates[i] for i in sol]


def main(s, t):
    shapes_total = 0
    for z in shapes(s, t):
        shapes_total += 1
        found = obstruct(z)
        if found is not None:
            print(
                "obstructed",
                s,
                t,
                "shape",
                shapes_total,
                repr(z),
                repr(found),
                flush=True,
            )
            return
    print("always compatible", s, t, "label patterns", shapes_total, flush=True)


if __name__ == "__main__":
    import sys

    main(*map(int, sys.argv[1:]))
