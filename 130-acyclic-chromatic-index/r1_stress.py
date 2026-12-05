#!/usr/bin/env python3
"""Finite adversarial checks. Run with Python 3, without -O."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, perm
from r1_cert import bivariate_counts, tree_counts


def edge(u, v):
    return (u, v) if u < v else (v, u)


def cycle(vertices):
    return tuple(
        edge(v, vertices[(i + 1) % len(vertices)]) for i, v in enumerate(vertices)
    )


def cycles_of(edges):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    result = []

    def walk(path):
        start, u = path[0], path[-1]
        for v in adj[u]:
            if v == start and len(path) >= 3 and path[1] < u:
                result.append(cycle(path))
            elif v > start and v not in path:
                walk(path + (v,))

    for v in adj:
        walk((v,))
    return result


def bad_cycles(state, cycles):
    return [
        c
        for c in cycles
        if all(e in state for e in c) and len({state[e] for e in c}) == 2
    ]


def proper(state):
    seen = set()
    for (u, v), col in state.items():
        if (u, col) in seen or (v, col) in seen:
            return False
        seen.update(((u, col), (v, col)))
    return True


def rotate(c, e):
    i = c.index(e)
    return c[i:] + c[:i]


def availability():
    E = tuple(combinations(range(4), 2))
    squares = [c for c in cycles_of(E) if len(c) == 4]
    checks = 0
    for colors in product(range(-1, 5), repeat=len(E)):
        state = {e: c for e, c in zip(E, colors) if c >= 0}
        if not proper(state) or bad_cycles(state, squares):
            continue
        for e in set(E) - state.keys():
            u, v = e
            incident = [{col for f, col in state.items() if z in f} for z in e]
            forbidden = set()
            for col in range(5):
                ext = dict(state)
                ext[e] = col
                if not proper(ext) or bad_cycles(ext, squares):
                    forbidden.add(col)
            assert len(forbidden) <= sum(map(len, incident)) <= 4
            assert len(forbidden - set.union(*incident)) <= len(
                set.intersection(*incident)
            )
            checks += 1
    for d in range(1, 13):
        state = {edge(0, 2 + i): i for i in range(d)}
        state.update({edge(1, 2 + d + i): d + i for i in range(d)})
        assert proper(state) and all(
            not proper({**state, (0, 1): c}) for c in range(2 * d)
        )
    print(
        f"4-cycle availability: {checks} partial-coloring extensions; sharp double stars."
    )


def tree_enumeration():
    limit = 30
    trees = {1: [()]}
    for n in range(2, limit + 1):
        available = [
            (s, r, t) for s, v in trees.items() for r, t in enumerate(v) if s <= n - 1
        ]
        result = []

        def fill(rem, start, children):
            if rem == 0:
                if len(children) >= 4 and len(children) % 2 == 0:
                    result.append(tuple(children))
                return
            for i in range(start, len(available)):
                size, rank, shape = available[i]
                if size > rem:
                    break
                fill(rem - size, i, children + [(size, rank)])

        fill(n - 1, 0, [])
        assert len(set(result)) == len(result)
        trees[n] = result
    counts = tree_counts(limit)
    histogram = Counter()
    internals = {}
    for n, shapes in trees.items():
        for i, t in enumerate(shapes):
            s = (1 + sum(internals[child] for child in t)) if t else 0
            internals[(n, i)] = s
            histogram[n, s] += 1
        assert counts[n] == len(shapes)
    assert {(n, s): c for n, s, c in bivariate_counts(limit)} == histogram
    print(
        f"Canonical tree enumeration and two exact DPs agree through 30 vertices ({sum(counts)} trees)."
    )


def gadget():
    center = cycle(tuple(range(12)))
    petals = {}
    state = {e: i % 2 for i, e in enumerate(center)}
    fresh = 12
    for i in range(0, 12, 2):
        u, v = i, i + 1
        vertices = (u, v) + tuple(range(fresh, fresh + 4))
        fresh += 4
        petal = cycle(vertices)
        petals[center[i]] = petal
        for j, e in enumerate(petal[1:]):
            state[e] = 2 + j % 2
    return center, petals, state


def trace_test(depth=4):
    center, petals, initial = gadget()
    all_cycles = cycles_of(initial)
    assert Counter(map(len, all_cycles)) == Counter(
        {6: 6, **{12 + 4 * j: comb(6, j) for j in range(7)}}
    )
    # Keep the canonical traversal selected for each face; orient all other cycles arbitrarily.
    orient = {frozenset(c): c for c in all_cycles}
    for c in (center, *petals.values()):
        orient[frozenset(c)] = c
    cycles = list(orient.values())
    assert proper(initial) and bad_cycles(initial, cycles) == [center]
    rank = {
        e: i for i, e in enumerate((*center, *(e for e in initial if e not in center)))
    }
    traces = set()
    shapes = set()
    paths = 0

    def generate(trigger, seq):
        if len(seq) == depth:
            yield seq
            return
        opts = set(rotate(center, trigger)[:-2]) & petals.keys()
        assert len(opts) == 5
        for f in opts:
            yield from generate(f, seq + (f,))

    for choices in generate(center[0], ()):
        state = initial.copy()
        stack = []
        visits = []
        encoding = []
        children = []
        writes = []
        for target in choices:
            writes.extend(((target, 3), (target, 0)))
        writes.append((choices[-1] if choices else center[0], 4))
        for where, new in writes:
            current = bad_cycles(state, cycles)
            assert len(current) == 1
            c = current[0]
            eligible = set(c) if not stack else set(c) & set(stack[-1][1])
            e = min(eligible, key=rank.__getitem__)
            rot = rotate(c, e)
            scope = rot[:-2]
            assert where in scope
            if stack:
                children[stack[-1][0]].append(len(visits))
            children.append([])
            stack.append((len(visits), scope))
            visits.append(c)
            encoding.append((e, rot[1], len(c) // 2))
            # All choices have positive probability, including choosing an old hue.
            for written in sorted(scope, key=rank.__getitem__):
                state[written] = new if written == where else state[written]
                assert proper(state)  # graph has no square
            assert all(0 <= col < 8 for col in state.values())
        assert not bad_cycles(state, cycles)  # all pending calls now return
        assert visits == [v for f in choices for v in (center, petals[f])] + [center]
        shape = []
        for i in reversed(range(len(visits))):
            assert children[i] == ([i + 1] if i + 1 < len(visits) else [])
            shape.append(len(visits[i]) - 2)
        # Run the separate validator on the same choices. It sees only triples,
        # the coloring, and its own fixed table of cycle orientations.
        validate = initial.copy()
        for (e, successor, k), (where, col) in zip(encoding, writes, strict=True):
            candidates = [
                rotate(c, e)
                for c in bad_cycles(validate, cycles)
                if len(c) == 2 * k and e in c and rotate(c, e)[1] == successor
            ]
            assert len(candidates) == 1 and where in candidates[0][:-2]
            validate[where] = col
        assert validate == state
        shapes.add(tuple(shape))
        traces.add(tuple(encoding))
        paths += 1
    assert len(shapes) == 1 and len(traces) == paths == 5**depth
    print(
        f"One fixed 42-edge graph: replayed all {paths} different {2 * depth + 1}-call validation inputs; one unmarked tree."
    )


def sibling_test():
    a = cycle((0, 1, 2, 3, 4, 5))
    b = cycle((1, 0, 6, 7, 8, 9))
    c = cycle((1, 2, 10, 6, 0, 11))
    shared = edge(0, 1)
    state = {e: i % 2 for i, e in enumerate(a)}
    state.update({e: 2 * (i % 2) for i, e in enumerate(b)})
    state.update({e: 3 + i % 2 for i, e in enumerate(c)})
    cycles = cycles_of(state)

    def check(expected):
        assert proper(state)
        assert {frozenset(x) for x in bad_cycles(state, cycles)} == {
            frozenset(x) for x in expected
        }

    check([c])
    ea, eb = c[0], c[3]
    assert {ea, eb} <= set(c[:-2])
    state[ea] = 1
    check([a])
    state[eb] = 2
    check([a, b])
    assert set(a) & set(b) == {shared} and shared not in rotate(a, ea)[:-2]
    state[ea] = 5
    check([b])
    state[eb] = 6
    check([])
    print(
        "Two sibling cycle-marks in an actual terminating execution share a seed edge."
    )


def static_switching_test():
    # Uniform law on full proper 4-acyclic colorings, including pinned events.
    E = tuple(combinations(range(4), 2))
    squares = [c for c in cycles_of(E) if len(c) == 4]
    q = 6
    d = 2
    A = q - 2 * d
    fibers = Counter()
    hits = Counter()
    candidates = {(0, 2), (0, 3)}
    pins = ((0, 1), (1, 2))
    for colors in product(range(q), repeat=len(E)):
        state = dict(zip(E, colors))
        if not proper(state) or bad_cycles(state, squares):
            continue
        key = tuple(state[e] for e in pins)
        fibers[key] += 1
        for f in candidates:
            hits[key, state[f]] += 1
    for key, den in fibers.items():
        for a in range(q):
            assert Q(hits[key, a], den) <= Q(len(candidates), A - 1 + len(candidates))
    print(
        "Static switching inequality checked for every target in all pinned K4 fibers."
    )


def orientation_test():
    edges = [edge(i, j) for i in range(3) for j in range(3, 6)]
    e = (0, 3)
    sextets = [rotate(c, e) for c in cycles_of(edges) if len(c) == 6 and e in c]
    assert len(sextets) == 4
    assert any(
        len({c[-1] if reverse else c[1] for reverse, c in zip(bits, sextets)}) == 4
        for bits in product((False, True), repeat=4)
    )
    print(
        "K3,3: independent positive traversals can give four successors of one edge (Delta-1=2)."
    )


def static_path_test():
    start = ((0, 1), (1, 2))
    edges = [*start, (2, 3), (3, 4), (4, 5), (0, 5), (2, 6), (6, 7), (7, 8), (0, 8)]
    cycles = cycles_of(edges)
    selected = [c for c in cycles if len(c) == 6 and set(start) <= set(c)]
    assert len(selected) == 2 and all(len(c) > 4 for c in cycles)
    q = 6

    def census(i, state, used):
        if i == len(edges):
            weight = perm(q - 2, used - 2)
            return weight, weight * bool(bad_cycles(state, selected))
        totals = hits = 0
        for col in range(min(q, used + 1)):
            trial = {**state, edges[i]: col}
            if proper(trial):
                n, h = census(i + 1, trial, max(used, col + 1))
                totals += n
                hits += h
        return totals, hits

    den, num = census(2, {start[0]: 0, start[1]: 1}, 2)
    assert 0 < Q(num, den) <= Q(1, 2) * Q(2, 3) ** 3
    print(f"Uniform two-hexagon fiber: exact oriented-start probability {Q(num, den)}.")


def validation_checks():
    # Each equality merge loses one live occurrence. Fresh assignments create
    # singleton classes. Check union-find rank on overlapping fixed schedules.
    c1 = cycle((0, 1, 2, 3, 4, 5))
    c2 = cycle((0, 1, 6, 7, 8, 9))
    E = sorted(set(c1 + c2))
    scripts = [rotate(c, e) for c in (c1, c2) for e in c]
    for seq in product(scripts, repeat=3):
        live = {e: i for i, e in enumerate(E)}
        parent = list(range(len(E)))
        rank = 0

        def find(a):
            while parent[a] != a:
                a = parent[a]
            return a

        for c in seq:
            for j in range(len(c) - 2):
                a, b = find(live[c[j]]), find(live[c[j + 2]])
                assert a != b
                parent[a] = b
                rank += 1
            for e in c[:-2]:
                live[e] = len(parent)
                parent.append(len(parent))
            assert len({find(v) for v in live.values()}) == len(E)
        assert rank == sum(len(c) - 2 for c in seq)
    # Exact first-cycle validation probability for C6, with seed colors possibly
    # assigned last. With a fixed proper alternating state, a successful repeat
    # requires four retentions, each chosen among precisely three hues.
    for order in (c1, c1[2:] + c1[:2], c1[::2] + c1[1::2]):

        def sample(i, state):
            if i == len(order):
                return Q(bool(bad_cycles(state, [c1])))
            e = order[i]
            legal = [j for j in range(4) if proper({**state, e: j})]
            return sum(sample(i + 1, {**state, e: j}) for j in legal) / len(legal)

        prob = sample(0, {})
        for repeats in range(4):
            assert 0 < prob * Q(1, 81) ** repeats <= Q(1, 16) ** (1 + repeats)
    print(
        "Fixed-cycle equality rank: 1728 overlapping schedules; exact C6 probabilities for three orders and repeated calls."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to execute the assertions.")
    availability()
    tree_enumeration()
    trace_test()
    sibling_test()
    orientation_test()
    validation_checks()
    static_switching_test()
    static_path_test()
