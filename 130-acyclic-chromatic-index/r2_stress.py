#!/usr/bin/env python3
"""Exact enumerations for R2. Standard library only, no sampling or external data."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, perm, prod

from r1_stress import edge, cycle, cycles_of, proper, bad_cycles, gadget


def count_colorings(edges, q, *, lists=None, visit=None, names=False):
    """Use color orbits only if labels are immaterial; check two-color connectivity on insertion."""
    edges = tuple(edges)
    choices = tuple(tuple(range(q)) if lists is None else tuple(lists[e]) for e in edges)
    names = names or lists is not None or visit is not None
    neighbor = {v: {} for e in edges for v in e}
    state = {}

    def fill(i, used):
        if i == len(edges):
            if visit:
                visit(state)
            return 1 if names else perm(q, used)
        u, v = e = edges[i]
        total = 0
        common = neighbor[u].keys() & neighbor[v].keys()
        for c in choices[i] if names else range(min(q, used+1)):
            if c in neighbor[u] or c in neighbor[v]:
                continue
            for a in common:
                w, col = u, a
                while col in neighbor[w]:
                    w = neighbor[w][col]
                    col = c if col == a else a
                if w == v:
                    break
            else:
                neighbor[u][c], neighbor[v][c] = v, u
                state[e] = c
                total += fill(i+1, max(used, c+1))
                del neighbor[u][c], neighbor[v][c], state[e]
        return total
    return fill(0, 0)


def legal(state, e, q, squares):
    return [c for c in range(q) if proper(trial := {**state, e: c}) and not bad_cycles(trial, squares)]


def audit():
    q, A = 10, 6
    default = cycle((0, 1, 2, 3, 4, 5, 6, 7))
    other = cycle((0, 1, 2, 8, 9, 10, 11, 12))
    probe = edge(9, 10)
    prescribed = {e: i % 2 for i, e in enumerate(other)}
    prescribed.update({e: 2+i%2 for i, e in enumerate(default[2:])})
    prescribed.update({edge(8, 11): 4, edge(9, 13): 2, edge(10, 14): 3})
    del prescribed[probe]
    all_edges = [*prescribed, probe]
    assert max(Counter(v for e in all_edges for v in e).values()) == 3
    all_cycles = cycles_of(all_edges)
    squares = [c for c in all_cycles if len(c) == 4]
    choices = [c for c in all_cycles if len(c) == 8 and set(other[:2]) <= set(c)]
    assert {frozenset(c) for c in choices} == {frozenset(other), frozenset(default)}
    assert len(squares) == 1 and len(all_edges) == 17
    prefix = {}
    for e, c in prescribed.items():
        assert c in legal(prefix, e, q, squares)[:A]
        prefix[e] = c
    allowed = legal(prefix, probe, q, squares)
    assert allowed == [0, 5, 6, 7, 8, 9]
    for a in allowed:
        bad = bad_cycles({**prefix, probe: a}, choices)
        assert list(map(frozenset, bad)) == ([frozenset(other)] if a == 0 else [])
    for label, scope in [('GKPT', set(other)), ('FLM', set(other)-set(other[:2]))]:
        alt = {**prefix, probe: 0}
        p = F(1, A)
        for e in (e for e in all_edges if e in scope):
            candidates = legal(alt, e, q, squares)
            chosen = 5 if e == probe else alt[e]
            assert chosen in candidates
            p /= len(candidates)
            alt[e] = chosen
        lower = F(1, A) + p
        assert lower > F(1, A)
        print(f'{label} last-write probability conditioned on initial prefix is at least {lower} > 1/6.')
    hx = cycle(range(6))
    leaf = edge(2, 6)
    partial = dict(zip((*hx, leaf), (0, 1, 2, 3, 2, 3, 0), strict=True))
    assert proper(partial) and not bad_cycles(partial, cycles_of(partial))
    assert [f for f, c in partial.items() if 2 in f and c == partial[hx[0]]] == [leaf]
    assert all(leaf not in c for c in cycles_of(partial))
    # Both hits in this shared late-pivot trial complete actual hexagons.
    u = edge(0,1)
    roots = [cycle((0,1,2,4,5,3)), cycle((0,1,2,6,7,3))]
    before = {edge(1,2):0, edge(0,3):0}
    for r, hue in zip(roots,(1,2),strict=True):
        before.update(dict(zip(r[2:5],(hue,0,hue),strict=True)))
    before.update({edge(0,8):3,edge(0,9):4,edge(1,10):5,edge(1,11):6,edge(2,3):7})
    cycles = cycles_of((*before,u))
    sq = [c for c in cycles if len(c) == 4]
    h = {}
    for e,c in before.items():
        assert c in legal(h,e,14,sq)[:8]
        h[e] = c
    allowed = legal(h,u,14,sq)
    assert allowed == [1,2,8,9,10,11,12,13]
    for c in allowed:
        assert sum(len(set(({**h,u:c})[e] for e in r)) == 2 for r in roots) == (c in (1,2))
    assert F(1,len(allowed)-1) == F(1,7) > F(1,8)
    print('Two successful hexagon alternatives: the second hit has conditional probability 1/7 after the first misses.')


def switching():
    E = tuple(combinations(range(4), 2))
    # The deliberately asymmetric lists include an edge on which target 0 is unavailable.
    for sets in [None, {e: [c for c in range(6) if c != i] for i, e in enumerate(E)}]:
        q = 6
        lists = {e: tuple(range(q)) for e in E} if sets is None else sets
        B = [e for e in E if 0 in e]
        for target in range(q):
            Hf = Counter()
            def hit(state):
                for f in B:
                    if state[f] == target:
                        Hf[f] += 1
            total = count_colorings(E, q, lists=lists, visit=hit)
            hit_count = sum(Hf.values())
            beta = total
            beta_restricted = total
            M = 0
            for f in B:
                reduced = tuple(e for e in E if e != f)
                ban = {e: [c for c in lists[e] if c != target or e not in B or e == f] for e in E}
                p = count_colorings(reduced, q, lists=ban)
                r = count_colorings(reduced, q, lists=lists)
                kept = count_colorings(E, q, lists=ban)
                assert Hf[f] <= p and kept == total-hit_count+Hf[f]
                upper = q - (len(B)-1)  # common palette upper bound
                assert hit_count-Hf[f] <= upper * (r-p)
                M = max(M, upper)
                beta = min(beta, F(total, r))
                if p:
                    beta_restricted = min(beta_restricted, F(kept, p))
            t = len(B)
            assert F(hit_count,total) <= F(t*M, 1) / (beta*(M+t-1))
            assert F(hit_count,total) <= t / (beta_restricted-1+t)
            if sets is None:
                assert F(hit_count,total) == F(t,q)
    print('Star switching: all six targets, common and unequal lists, all deletion fibers counted.')


def flm_coupling():
    C = cycle(range(6))
    def kernel(initial, scope, limit):
        branches = [(initial,F(1))]
        for e in scope:
            nxt = []
            for state, p in branches:
                options = legal(state,e,4,[])[:limit]
                nxt.extend(({**state,e:c},p/len(options)) for c in options)
            branches = nxt
        return [(s,p) for s,p in branches if len(set(s.values())) == 2]
    starts = kernel({},C,2)
    assert sum(p for _,p in starts) == F(1,16)
    main_exact2 = validator = F(0)
    for state,p in starts:
        repeated = kernel(state,C[2:],2)
        for after,w in repeated:
            main_exact2 += p*w*(1-sum(v for _,v in kernel(after,C[2:],2)))
        validator += p*sum(v for _,v in kernel(state,C[2:],None))
    assert main_exact2 == F(15,4096) > validator == F(1,1296)
    print(f'FLM (4.7), C6: exact forest probability {main_exact2} > validator success {validator}.')


def induction():
    E = tuple(combinations(range(4), 2))
    q, d = 8, 2
    counts = {}
    for n in range(len(E)+1):
        for H in combinations(E, n):
            value = count_colorings(H, q)
            counts[H] = value
            for f in H:
                prev = counts[tuple(e for e in H if e != f)]
                # value/prev >= d*(1+sqrt(5))/2, exact integer predicate.
                assert 2*value-d*prev >= 0 and (2*value-d*prev)**2 >= 5*(d*prev)**2
    # Exhaust every edge-deletion step on the hexagon, where the long-cycle term is active.
    hx = cycle(range(6))
    lists = {e: [c for c in range(5) if c != i%5] for i, e in enumerate(hx)}
    counts = {}
    for n in range(7):
        for H in combinations(hx, n):
            value = counts[H] = count_colorings(H, 5, lists=lists)
            for f in H:
                prev = counts[tuple(e for e in H if e != f)]
                assert 2*value >= prev and (2*value-prev)**2 >= 5*prev**2
    reduced = hx[1:]
    pins = {hx[0]: [0]}
    local = {e: ([1, 2, 3] if set(e)&set(hx[0]) else range(4)) for e in reduced}
    extensions = count_colorings(hx, 4, lists={**local, **pins})
    relaxed = count_colorings(reduced, 4, lists=local)
    assert relaxed-extensions == 3
    print(f'C6 one pinned edge: {extensions} exact extensions, {relaxed} after deletion and neighbor-list restriction.')


def saturation():
    # A feasible pinned fiber with one legal color on uv despite a palette of 4d.
    d, q = 3, 12
    u, v = 0, 1
    f = edge(u, v)
    state, fresh, color = {}, 2, d
    for a, sizes in enumerate((3, 3, 2)):
        x, y = fresh, fresh+1
        fresh += 2
        state[edge(u, x)] = state[edge(v, y)] = a
        for _ in range(sizes):
            z, w = fresh, fresh+1
            fresh += 2
            state[edge(x,z)] = state[edge(w,y)] = color
            state[edge(z,w)] = a
            color += 1
    assert max(Counter(w for e in (*state, f) for w in e).values()) == d+1
    all_cycles = cycles_of((*state, f))
    assert proper(state) and not bad_cycles(state, all_cycles)
    assert legal(state, f, q, all_cycles) == [11]
    print('Feasible all-pinned boundary at Delta=4, Q=12: exactly one extension.')


def interaction_checks():
    # Enumerate shared endpoint colors on a three-edge path.
    P = (edge(0,1), edge(1,2), edge(2,3))
    for q in (3, 5, 9):
        hits = 0
        def shared(state):
            nonlocal hits
            hits += state[P[0]] == state[P[2]]
        size = count_colorings(P, q, visit=shared)
        assert F(hits,size) == F(1,q-1) > F(1,q)
    # Uniform proper background on C6. Heat-bath one edge only on a two-colored state.
    hx = cycle(range(6))
    q, total, before, after = 4, 0, 0, F(0)
    for word in product(range(q), repeat=6):
        state = dict(zip(hx,word,strict=True))
        if not proper(state):
            continue
        total += 1
        if len(set(word)) != 2:
            continue
        before += 1
        options = legal(state, hx[0], q, [])
        remains = sum(bool(bad_cycles({**state,hx[0]:c},[hx])) for c in options)
        after += F(remains,len(options))
    assert before == q*(q-1) and after*(q-1) == before
    print(f'C6 adaptive heat bath: bichromatic mass {F(before,total)} goes to {after/total}.')
    # Count bad extensions for fixed cycles and compare with their erasure images.
    for vertices, q in [(range(6),4),(range(8),4)]:
        C = cycle(vertices)
        f = C[0]
        def append_bad(state):
            nonlocal losses
            for col in range(q):
                trial = {**state, f: col}
                if proper(trial) and bad_cycles(trial,[C]):
                    losses += 1
        losses = 0
        count_colorings(C[1:],q,visit=append_bad)
        retained = count_colorings(C[1:3],q)
        assert losses == retained == q*(q-1)


def petal_count(n, q, missing_first=False, path_length=5):
    # Track all two-color pairs still capable of traversing every block of the ring.
    pairs = list(map(frozenset, combinations(range(q), 2)))
    full = (1 << len(pairs))-1
    trans = defaultdict(Counter)
    for missing, left, right in product((False, True), range(q), range(q)):
        for direct in ([None] if missing else range(q)):
            if direct in (left,right):
                continue
            for path in product(range(q), repeat=path_length):
                if path[0] in (left,direct) or path[-1] in (right,direct) or any(x == y for x,y in zip(path,path[1:])):
                    continue
                colors = frozenset(path)
                if direct is not None and len(colors | {direct}) == 2:
                    continue
                mask = sum(1 << i for i,pair in enumerate(pairs) if left in pair and right in pair
                           and (direct in pair or colors <= pair))
                trans[missing,left,right][mask] += 1
    dp = {(0,full): 1}  # fixed connector 0; multiply its color orbit back at the end
    for i in range(n):
        nxt = Counter()
        for (left,prior), value in dp.items():
            for right in ([0] if i == n-1 else range(q)):
                for mask, k in trans[missing_first and i == 0,left,right].items():
                    nxt[right,prior & mask] += k*value
        dp = nxt
    return q*dp.get((0,0), 0)


def petal_inclusion_exclusion(n, q, missing_first=False):
    # An odd route has an even number of color changes from its first edge to its last.
    # Therefore any alternating global circuit has identical colors on all connectors.
    def block(missing, outgoing):
        x, y = 0, 1
        detour = (edge(x,2),edge(2,3),edge(3,4),edge(4,5),edge(5,y))
        E = list(detour) if missing else [*detour,edge(x,y)]
        for_connector = {edge(x,6):0, edge(y,7):outgoing}
        total = one = two = 0
        def finish(state):
            nonlocal total, one, two
            if not proper({**state,**for_connector}):
                return
            total += 1
            use = set()
            if not missing:
                use.add(state[edge(x,y)])
            word = tuple(state[e] for e in detour)
            a = word[0]
            if word == (a,0,a,0,a):
                use.add(a)
            one += 1 in use
            two += {1,2} <= use
        count_colorings(E,q,visit=finish)
        return total, one, two
    uniform, transverse, singles, doubles = [], [], [], []
    for missing, times in [(missing_first,1),(False,n-1)]:
        same, one, two = block(missing,0)
        diff, _, _ = block(missing,1)
        uniform.append((same+(q-1)*diff)**times)
        transverse.append((same-diff)**times)
        singles.append(one**times)
        doubles.append(two**times)
    local = prod(uniform)+(q-1)*prod(transverse)
    bad = q*((q-1)*prod(singles)-comb(q-1,2)*prod(doubles))
    return local-bad


def star_extension():
    for E, q in [(tuple(combinations(range(4),2)),5),
                 (tuple((u,v) for u in range(3) for v in range(3,6)),5)]:
        rows = [v for u,v in E if u == 0]
        rest = [e for e in E if 0 not in e]
        total = 0
        def verify(state):
            nonlocal total
            at = defaultdict(dict)
            for (u,v),c in state.items():
                at[u][c], at[v][c] = v,u
            options = {x:[a for a in range(q) if a not in at[x]] for x in rows}
            incompatible = set()
            for x in rows:
                for a in options[x]:
                    conflicts = []
                    for b in at[x]:
                        w, hue = x,b
                        while hue in at[w]:
                            w = at[w][hue]
                            hue = a if hue == b else b
                        if w in options and w != x and hue == b:
                            conflicts.append((w,b))
                    assert len(conflicts) <= len(at[x])
                    for target in conflicts:
                        incompatible.add(((x,a),target))
            assert all((y,x) in incompatible for x,y in incompatible)
            for selection in product(*(options[x] for x in rows)):
                if len(set(selection)) != len(rows):
                    continue
                chosen = tuple(zip(rows,selection))
                if not any((x,y) in incompatible for x,y in combinations(chosen,2)):
                    total += 1
        count_colorings(rest,q,visit=verify)
        assert total == count_colorings(E,q)
    print('Star extension: exact independent-transversal counts agree with the acyclic counts on K4 and K3,3.')


def censuses():
    bip = tuple((u, v) for u in range(3) for v in range(3,6))
    petersen = (*cycle(range(5)), *cycle((5,7,9,6,8)), *((i,i+5) for i in range(5)))
    # A small tree attached to a K4 gives a dense/sparse instance.
    ds = ((0,1),(0,2),(0,3),(1,4),(1,5))
    mixed = (*combinations(range(4),2), (3,4), (4,5), (4,6), (5,7), (5,8))
    for label, E, q in [('K4', tuple(combinations(range(4),2)),5), ('K3,3',bip,5),
                        ('Petersen',petersen,4),('double star',ds,6),('clique with tree',mixed,5)]:
        total = count_colorings(E,q)
        reduced = count_colorings(E[1:],q)
        assert 0 < total <= q*reduced
        if label == 'double star':
            assert total == q*perm(q-1,2)**2
        if label == 'clique with tree':
            assert total == count_colorings(tuple(combinations(range(4),2)),q)*(q-3)*perm(q-1,2)**2
        print(f'{label}, Q={q}: N={total}, N(first edge removed)={reduced}.')
    # Independent exhaustive coloring of a small ring verifies the transfer and edge deletion.
    ring = (*cycle(range(4)), edge(0,4),edge(4,5),edge(5,1),edge(2,6),edge(6,7),edge(7,3))
    for missing in (False,True):
        E = tuple(e for e in ring if not missing or e != (0,1))
        for q in (3,4):
            assert count_colorings(E,q) == petal_count(2,q,missing,3)
    center, petals, state = gadget()
    all_cycles = cycles_of(state)
    assert len(state) == 42 and len(petals) == 6 and len(all_cycles) == 70
    for q in (3,4):
        total = petal_count(6,q)
        reduced = petal_count(6,q,True)
        assert total == petal_inclusion_exclusion(6,q)
        assert reduced == petal_inclusion_exclusion(6,q,True)
        assert 0 < total <= q*reduced
        print(f'42-edge petal ring, Q={q}: N={total}, N(one direct edge removed)={reduced}.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    audit()
    flm_coupling()
    switching()
    induction()
    saturation()
    interaction_checks()
    star_extension()
    censuses()
