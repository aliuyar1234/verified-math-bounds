"""Structured geometric exchange, root, blue-overlap and conflict checks."""

from collections import Counter
from itertools import combinations
from r1_certificates import masks, union, optimum_packings, overlapping_gadgets
from r1_stress import geometry
from r2_stress import rotate, inspect
from r2_obstructions import shapes, obstruct


def atlas(n):
    ed = geometry(n)[0]
    indices = {e: 1 << i for i, e in enumerate(ed)}

    def face(a, b, c):
        return sum(indices[tuple(sorted(e))] for e in combinations((a, b, c), 2))

    def edge(a, b):
        return indices[tuple(sorted((a, b)))]

    return face, edge


def stars():
    for deg in (2, 3, 4):
        for kind in ("absent", "single", "spine", "duplicate"):
            face, e = atlas(16)
            edges = geometry(16)[0]
            root = (face(0, 1, 2), face(0, 1, 3))
            frames = [root]
            singles = []
            extras = 0
            if kind == "single":
                singles = [face(2, 3, 15)]
            if kind == "spine":
                frames.insert(0, (face(2, 3, 14), face(2, 3, 15)))
                extras |= e(14, 15)
            if kind == "duplicate":
                frames.insert(0, (face(14, 15, 2), face(14, 15, 3)))
                extras |= e(2, 3)
            for i, (u, v) in enumerate([(0, 2), (0, 3), (1, 2), (1, 3)][:deg]):
                a = 4 + 2 * i
                frames.append((face(a, a + 1, u), face(a, a + 1, v)))
            graph = union(singles) | union(union(f) for f in frames) | extras
            ts = [z for z in masks(16) if z & graph == z]
            assert len(next(optimum_packings(ts, False))) == len(singles) + len(frames)
            ct = Counter()
            p, g, f = rotate(ts, graph, edges, singles, frames, set(), ct)
            assert ct["max_incoming"] >= deg
            print(
                "receiver", deg, kind, "defects, best saving, free opposites", p, g, f
            )


def conflict_test():
    # Exhaust multisets on the four endpoints of a disjoint pair A,B.
    # x=0,1,2,3 represents the four cross pairs; groups are single labels.
    from itertools import combinations_with_replacement

    A = {0, 1}
    B = {2, 3}
    cross = [{i, j} for i in A for j in B]
    cases = 0
    for h in (2, 3):
        for C in [set()] if h == 2 else [A, B, *cross]:
            for ix in combinations_with_replacement(range(4), 8 - h):
                other = [cross[i] for i in ix]
                if C and any(not e & C for e in other):
                    continue
                if any(sum(v in e for e in [A, B, C, *other]) > 4 for v in range(4)):
                    continue
                ct = Counter(ix)
                cases += 1
                assert any(
                    ct[i] and ct[3 - i] and ct[i] + ct[3 - i] > 3 for i in (0, 1)
                )
    print(
        "eight-candidate patterns surviving capacity tests",
        cases,
        "all violate a single capacity",
    )


def dependency_trials():
    from random import Random

    rng = Random(76381)
    checked = 0
    best_slack = None
    for _ in range(1200):
        n = rng.randrange(2, 12)
        reps = {j for j in range(n) if rng.random() < 0.77}
        slots = [[None] * 4 for _ in range(n)]
        arcs = {}
        for i in sorted(reps):
            if rng.random() < 0.86:
                choices = [
                    (j, k)
                    for j in range(n)
                    if i != j
                    for k in range(4)
                    if slots[j][k] is None
                ]
                if choices:
                    j, k = rng.choice(choices)
                    slots[j][k] = i
                    arcs[i] = j
        demands = {}
        for j in set(range(n)) - reps:
            options = [i for i in reps if arcs.get(i) != j]
            if options and rng.random() < 0.8:
                demands[j] = rng.choice(options)
        rlist = sorted(reps)
        best = 0
        for bit in range(1 << len(rlist)):
            changed = {i for k, i in enumerate(rlist) if bit >> k & 1}
            gain = 0
            for j in range(n):
                available = [int(i is not None and i not in changed) for i in slots[j]]
                if j in changed:
                    gain += max(
                        available[0] + available[3], available[1] + available[2]
                    )
                elif j not in reps and demands.get(j) in changed:
                    gain -= int(not (any(available[:2]) and any(available[2:])))
            best = max(best, gain)
        slack = 3 * best + 4 * (n - len(reps)) - len(arcs)
        assert slack >= 0
        best_slack = slack if best_slack is None else min(best_slack, slack)
        checked += 1
    print("abstract rotation systems", checked, "minimum integer slack", best_slack)


def naive_drop():
    face, e = atlas(5)
    red = e(0, 1) | e(2, 3) | e(0, 2)
    T = face(0, 1, 4)
    U = face(2, 3, 4)
    Z = face(0, 2, 4)
    graph = T | U | Z
    W = (T | U) & ~red
    family = [t for t in masks(5) if t & graph == t]
    assert set(family) == {T, U, Z} and len(next(optimum_packings(family, False))) == 2
    red_bought = (T | U) & red
    cut_cover = (W & ~(e(0, 4) | e(2, 4))) | red_bought
    assert not cut_cover & Z and cut_cover & T and cut_cover & U
    print("naive simultaneous W drops leave exactly one missed triangle")


def main():
    naive_drop()
    stars()
    conflict_test()
    dependency_trials()
    overlapping_gadgets()
    face, e = atlas(8)
    base = [face(0, 2, 4), face(1, 2, 5), face(0, 3, 6), face(1, 3, 7)]
    graph = union([*base, face(2, 4, 5), face(3, 6, 7), face(0, 1, 2), face(0, 2, 3)])
    ct = Counter()
    inspect(8, graph, ct, True)
    print("weighted root example", dict(sorted(ct.items())))
    for a, b in [(2, 2), (2, 3), (3, 3)]:
        total = bad = 0
        for shape in shapes(a, b):
            total += 1
            bad += obstruct(shape) is not None
            if a == b == 3:
                assert obstruct(shape, independent=True) is None
        print("two-single local patterns", a, b, total, bad)
        if a == b == 3:
            assert bad == 0 and total == 43


if __name__ == "__main__":
    main()
