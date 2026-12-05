#!/usr/bin/env python3
"""Track 156. Exact local certificates and independent finite-instance checks."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import ceil
from random import Random

E5 = (F(0), F(1, 5), F(9, 35), F(11, 35), F(37, 105), F(109, 285))
W5 = (F(0), F(1, 5), F(9, 35), F(4, 13), F(26, 75), F(6983, 18525))
W6 = (F(0), F(5, 28), F(2, 9), F(16, 63), F(2, 7), F(926, 2961), F(56452, 168777))
ROWS = [(5, 4, 14, E5), (5, 5, 18, E5), (5, 5, 18, W5),
        (6, 5, 22, W6), (6, 6, 27, W6)]


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def mask_of(items):
    return sum(1 << x for x in set(items))


def profiles(k, D, t):
    """Enumerate all trace-count vectors satisfying the incidence constraints."""
    L = D * (k - 1) + 1 - t

    def extend(s, remaining, budget, prefix):
        if s == k:
            if remaining % k == 0:
                yield prefix + (remaining // k,)
            return
        maximum = min(remaining // s, budget // (s * (k - s))) if k - s <= L else 0
        for count in range(maximum + 1):
            yield from extend(s + 1, remaining - s * count,
                              budget - s * (k - s) * count, prefix + (count,))

    yield from extend(1, D * t, L * t, ())


def greedy_bound(sizes, u):
    """Cover upper bound from sorted lower bounds on trace sizes."""
    b = len(sizes)
    picks = 0
    while b:
        assert u > 0
        required = sum(min(s, u) for s in sizes[:b])
        hit = ceil(F(required, u))
        assert 1 <= hit <= b
        b -= hit
        u -= 1
        picks += 1
    return picks


def dense_budget(k, D, t, sizes):
    """Integer cover cost certified for this profile in the low-repeat case."""
    L = D * (k - 1) + 1 - t
    cap = L // 2
    repeats = min(t * L - sum(s * (k - s) for s in sizes),
                  t * cap - sum(s * max(0, k - s - L + cap) for s in sizes))
    assert repeats >= 0
    best = greedy_bound(sizes, t)
    for s in set(sizes):
        c = sizes.count(s)
        pair_cost = min((s * cap) // 2, ((cap + 1) * repeats) // (2 * c))
        hit = max(1, s * (D - 1) + 1 - pair_cost)
        other = list(sizes)
        other.remove(s)
        remaining = max(0, len(sizes) - hit)
        best = min(best, s + greedy_bound(other[:remaining], t - s))
    return best


def coefficients(k, w):
    b = (1 - w[-1]) / k
    return w[-1] - b, b


def check_algebra():
    assert 7 * W5[2] + W5[1] == 2 > 7 * (F(1, 4) + F(1, 260)) + F(1, 5)
    assert W5[3] == F(3, 10) + F(2, 260) and W5[4] == F(7, 20) - F(1, 300)
    assert W5[2] >= F(1, 4) + F(1, 260)
    assert 9 * W6[2] == 2
    assert tuple(28 * W6[i] for i in range(1, 5)) == (5, 6 + F(2, 9), 7 + F(1, 9), 8)
    assert E5[2] == F(2, 5) - F(1, 7)
    assert E5[3] + 12 * (E5[3] - E5[2]) == 1
    assert F(2453, 6500) - W5[-1] == F(161, 370500)
    assert F(946, 2821) - W6[-1] == F(58850, 68017131)
    assert F(1, 3) < W6[-1] < F(17, 50)
    assert F(4, 11) < F(3, 8) < W5[-1] < F(2453, 6500) < E5[-1] < F(17, 44)
    assert F(946, 2821) == F(4, 13) + F(6, 217) < F(4549, 13299) < F(5138, 14145)
    assert F(2453, 6500) == W5[4] + (1 - W5[4] - (W5[4] - W5[3])) / 20
    old_five = W5[:5] + (F(2453, 6500),)
    old_a, old_b = coefficients(5, old_five)
    assert (old_a, old_b) == (F(8218, 32500), F(4047, 32500))
    assert old_a + 6 * old_b == 1
    assert all(weight <= old_a + old_b * i / 5 for i, weight in enumerate(old_five))
    lines = [(5, E5, 369, 176, 1425), (5, W5, 23373, 11542, 92625),
             (6, W6, 226387, 112325, 1012662)]
    for k, w, A, B, Q in lines:
        a, b = coefficients(k, w)
        assert (a, b) == (F(A, Q), F(B, Q))
        assert a > 0 and b > 0 and a + (k + 1) * b == 1
        increments = [y - x for x, y in zip(w, w[1:])]
        assert increments == sorted(increments, reverse=True) and increments[-1] > 0
        assert all(w[i] <= a + b * i / k for i in range(k + 1))

    expected = [(30, F(3, 35)), (58, F(423, 665)), (58, F(3348, 6175)),
                (281, F(418, 423)), (576, F(4198, 56259))]
    for (k, D, t, w), certificate in zip(ROWS, expected, strict=True):
        M = (k - 1) * D
        q = F(M + 2 - t, 2)
        step = w[D] - w[D - 1]
        previous = w[D - 1] - w[D - 2]
        assert w[D] + M * step + q * (previous - step) == 1
        for count in range(1, D + 1):
            for d in range(count, D + 1):
                cheap = int(d == D)
                assert w[d] - w[d - count] >= cheap * step + (count - cheap) * previous
        least, count = None, 0
        for profile in profiles(k, D, t):
            sizes = [s for s, c in enumerate(profile, 1) for _ in range(c)]
            assert sum(sizes) == D * t
            h = k * len(sizes) - D * t
            gap = t * w[D] + h * step - dense_budget(k, D, t, sizes)
            assert gap >= 0, (k, D, t, profile, gap)
            least = gap if least is None else min(least, gap)
            count += 1
        assert (count, least) == certificate
        print(f"k={k} D={D} clique={t} w[D]={w[D]}  profiles={count}  minimum slack={least}")


def exact_cover(n, edges):
    """Minimum cover, branching on a required edge; indexed copies stay distinct."""
    return exact_solution(n, tuple(edges)).bit_count()


@lru_cache(maxsize=8192)
def exact_solution(n, edges):
    incidence = [0] * n
    for j, edge in enumerate(edges):
        assert edge and edge < 1 << n
        for x in bits(edge):
            incidence[x] |= 1 << j

    @lru_cache(None)
    def visit(live):
        if not live:
            return 0
        e = edges[(live & -live).bit_length() - 1]
        options = [1 << x | visit(live & ~incidence[x]) for x in bits(e)]
        return min(options, key=int.bit_count)

    return visit((1 << len(edges)) - 1)


def degree_list(n, edges):
    return [sum((e >> x) & 1 for e in edges) for x in range(n)]


def potential(degrees, w):
    return sum((w[d] for d in degrees), F(0))


def independent_set(candidates, adjacency):
    @lru_cache(None)
    def solve(allowed):
        if not allowed:
            return 0
        bit = allowed & -allowed
        x = bit.bit_length() - 1
        include = bit | solve(allowed & ~bit & ~adjacency[x])
        exclude = solve(allowed ^ bit)
        return include if include.bit_count() >= exclude.bit_count() else exclude
    return solve(candidates)


def check_dense(n, edges, C, k, D, w):
    trace = [e & C for e in edges if e & C]
    t = C.bit_count()
    sizes = sorted(e.bit_count() for e in trace)
    assert sum(sizes) == D * t
    neigh = {x: 0 for x in bits(C)}
    for e in edges:
        for x in bits(e & C):
            neigh[x] |= e ^ (1 << x)
    cap = (D * (k - 1) + 1 - t) // 2
    assert all((nb | (1 << x)) & C == C and
               D * (k - 1) - nb.bit_count() <= cap for x, nb in neigh.items())
    masks = {x: mask_of(i for i, e in enumerate(trace) if (e >> x) & 1) for x in bits(C)}
    all_edges = (1 << len(trace)) - 1
    L = D * (k - 1) + 1 - t
    pair = {(x, y): (masks[x] & masks[y]).bit_count() - 1 for x, y in combinations(bits(C), 2)}
    holes = [k - e.bit_count() for e in trace]
    for x in masks:
        repeat = sum(z for ends, z in pair.items() if x in ends)
        assert 0 <= repeat == L - sum(holes[j] for j in bits(masks[x]))
        assert repeat <= cap
    R = min(t * L - sum(s * (k - s) for s in sizes),
            t * cap - sum(s * max(0, k - s - L + cap) for s in sizes))
    assert 2 * sum(pair.values()) <= R
    for j in set(sizes):
        c = sizes.count(j)
        limit = min(j * cap // 2, (cap + 1) * R // (2 * c))
        traces = [e for e in trace if e.bit_count() == j]
        F0 = min(traces, key=lambda e: sum(pair[ends] for ends in combinations(bits(e), 2)))
        assert sum(pair[ends] for ends in combinations(bits(F0), 2)) <= limit
        assert sum(bool(e & F0) for e in trace) >= j * (D - 1) + 1 - limit

    def complete(start):
        live = all_edges
        for x in bits(start):
            live &= ~masks[x]
        cover = start
        while live:
            x = max(masks, key=lambda x: (live & masks[x]).bit_count())
            cover |= 1 << x
            live &= ~masks[x]
        return cover

    best = complete(0)
    for e in set(trace):
        T = complete(e)
        if T.bit_count() < best.bit_count():
            best = T
    assert best & ~C == 0 and all(best & e for e in trace)
    assert best.bit_count() <= dense_budget(k, D, t, sizes)
    after = [e for e in edges if not e & C]
    drop = potential(degree_list(n, edges), w) - potential(degree_list(n, after), w)
    assert best.bit_count() <= drop


def check_uniform(n, edges, k, counters):
    edges = tuple(edges)
    tau = exact_cover(n, edges)
    degree = degree_list(n, edges)
    D = max(degree, default=0)
    distinct = tuple(dict.fromkeys(edges))
    assert tau == exact_cover(n, distinct)
    for w in ([W5, E5] if k == 5 else [W6]):
        a, b = coefficients(k, w)
        assert tau <= a * n + b * len(edges)
        if D <= k:
            assert tau <= potential(degree, w)
    if D > k:
        x = degree.index(D)
        residual = tuple(e for e in edges if not e & (1 << x))
        assert len(edges) - len(residual) == D and tau <= 1 + exact_cover(n, residual)
        counters["high"] += 1
        return
    if D == 0:
        return
    adj = [0] * n
    for e in edges:
        for x in bits(e):
            adj[x] |= e ^ (1 << x)
    for kk, d, t, w in ROWS:
        if (k, D) != (kk, d):
            continue
        high = mask_of(x for x in range(n) if degree[x] == D)
        M = D * (k - 1)
        repeated = [x for x in bits(high) if 2 * (M - adj[x].bit_count()) >= M + 2 - t]
        S = independent_set(high, adj)
        pack = 2 * high.bit_count() <= (M + t) * S.bit_count()
        moves = [1 << x for x in repeated]
        if pack:
            moves.append(S)
            counters["pack"] += 1
        counters["repeat"] += len(repeated)
        # All small stress inputs are too small for the dense alternative.
        if n < t:
            assert moves
        for move in moves:
            rest = tuple(e for e in edges if not e & move)
            price = move.bit_count()
            assert len(edges) - len(rest) == price * D
            assert price <= potential(degree, w) - potential(degree_list(n, rest), w)
            assert tau <= price + exact_cover(n, rest)
    if k == 5 and D <= 2:
        # Maximum matching in the loopless multigraph on indexed hyperedges.
        shared = [tuple(j for j, e in enumerate(edges) if (e >> x) & 1)
                  for x in range(n) if degree[x] == 2]
        graph = [0] * len(edges)
        for u, v in shared:
            graph[u] |= 1 << v
            graph[v] |= 1 << u

        @lru_cache(None)
        def matching(live):
            if not live:
                return 0
            bit = live & -live
            x = bit.bit_length() - 1
            rest = live ^ bit
            return max([matching(rest)] + [1 + matching(rest ^ (1 << y))
                                            for y in bits(rest & graph[x])])
        nu = matching((1 << len(edges)) - 1)
        assert len(shared) <= 7 * nu and tau == len(edges) - nu
        counters["matching"] += 1
    if k == 5 and D == 3:
        for x in (j for j in range(n) if degree[j] == 3):
            rest = tuple(e for e in edges if not (e >> x) & 1)
            assert potential(degree, E5) - potential(degree_list(n, rest), E5) >= 1
            assert tau <= 1 + exact_cover(n, rest)
        counters["degree3"] += 1


def plane(q):
    """Projective lines over F_3, F_4, or F_5. F_4 uses x^2+x+1."""
    def mult(a, b):
        if q != 4:
            return (a * b) % q
        v = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
        return v ^ 7 if v & 4 else v

    def add(a, b):
        return a ^ b if q == 4 else (a + b) % q

    offset = q * q
    edges = [mask_of([x * q + add(mult(s, x), b) for x in range(q)] + [offset + s])
             for s in range(q) for b in range(q)]
    edges += [mask_of(list(range(x * q, (x + 1) * q)) + [offset + q]) for x in range(q)]
    edges.append(mask_of(range(offset, offset + q + 1)))
    return offset + q + 1, tuple(edges)


def exercise_designs(rng, counters):
    for k, t, w in [(5, 18, W5), (6, 27, W6)]:
        n, lines = plane(k - 1)
        assert all(e.bit_count() == k for e in lines)
        assert all((e & f).bit_count() == 1 for e, f in combinations(lines, 2))
        assert degree_list(n, lines) == [k] * n
        assert ceil(F(len(lines), k)) == k and all(lines[0] & e for e in lines)
        # Keep every incidence on the clique. Split some outside vertices into
        # fresh degree-one copies; outside endpoints may also stay coincident.
        # Exhaust all omitted triples in the order-four plane and all omitted
        # quadruples in a fixed 16-point set in the order-five plane.
        for omitted in combinations(range(n if k == 5 else 16), n - t):
            C = ((1 << n) - 1) ^ mask_of(omitted)
            edges = []
            fresh = n
            for line in lines:
                e = line
                for x in bits(line & ~C):
                    if rng.randrange(3) == 0:
                        e = (e ^ (1 << x)) | (1 << fresh)
                        fresh += 1
                edges.append(e)
            # Fuse one outside slot from each of two lines meeting inside C.
            # Only their common point can acquire a repeated outside neighbor.
            available = [i for i, e in enumerate(edges) if e & ~C]
            for i, j in combinations(available, 2):
                if edges[i] & edges[j] & C:
                    for idx in (i, j):
                        outside = edges[idx] & ~C
                        edges[idx] = (edges[idx] ^ (outside & -outside)) | (1 << fresh)
                    fresh += 1
                    break
            check_dense(fresh, edges, C, k, k, w)
            counters["dense"] += 1
    # Uniformly padded finite planes also test the repeated-incidence move.
    for q in (3, 4):
        n, lines = plane(q)
        clone = 1 << n
        edges = []
        fresh = n + 1
        for line in lines:
            if line & 1:
                edges.append(line | clone)
            else:
                edges.append(line | (1 << fresh))
                fresh += 1
        k, D = q + 2, q + 1
        w = E5 if k == 5 else W6
        degrees = degree_list(fresh, edges)
        rest = [e for e in edges if not e & 1]
        assert max(degrees) == D
        assert potential(degrees, w) - potential(degree_list(fresh, rest), w) >= 1


def exercise_graphs(counters):
    def examine(adj, minimum):
        n = len(adj)
        assert min(e.bit_count() for e in adj) >= minimum
        assert all(not e & (1 << x) for x, e in enumerate(adj))
        # Count domination from the selected side, independently of hitting.
        universe = (1 << n) - 1
        dominated = [0] * (1 << n)
        best = n
        for T in range(1, 1 << n):
            bit = T & -T
            dominated[T] = dominated[T ^ bit] | adj[bit.bit_length() - 1]
            if dominated[T] == universe:
                best = min(best, T.bit_count())
        assert best == exact_cover(n, adj)
        for k, w in [(5, W5), (6, W6)]:
            if k <= minimum:
                trimmed = tuple(mask_of(tuple(bits(e))[:k]) for e in adj)
                assert best <= exact_cover(n, trimmed) <= n * w[-1]
        counters["ONH"] += 1

    for n in (6, 7, 8):
        pairs = tuple(combinations(range(n), 2))
        for amount in range(4):
            for missing in combinations(pairs, amount):
                adj = [((1 << n) - 1) ^ (1 << x) for x in range(n)]
                for u, v in missing:
                    adj[u] ^= 1 << v
                    adj[v] ^= 1 << u
                d = min(e.bit_count() for e in adj)
                if d >= 5:
                    examine(tuple(adj), d)
    for k in (5, 6):
        part = (1 << k) - 1
        examine((part << k,) * k + (part,) * k, k)


def stress():
    rng = Random(156)
    ctr = dict.fromkeys(("high", "pack", "repeat", "matching", "degree3", "dense", "ONH"), 0)
    instances = 0

    def run(n, edges, k):
        nonlocal instances
        check_uniform(n, edges, k, ctr)
        instances += 1

    for k in (5, 6):
        run(0, (), k)
        run(k + 3, (), k)
        n = k + 1
        options = [((1 << n) - 1) ^ (1 << x) for x in range(n)]
        # Every indexed multiplicity vector with entries 0,1,2.
        for counts in product(range(3), repeat=len(options)):
            edges = [e for e, c in zip(options, counts) for _ in range(c)]
            run(n, edges, k)
        # Every multiset of up to three k-edges on k+2 vertices.
        n = k + 2
        options = tuple(mask_of(c) for c in combinations(range(n), k))
        for count in range(4):
            for edges in combinations_with_replacement(options, count):
                run(n, edges, k)

        for _ in range(350):
            n = rng.randrange(k, k + 6)
            edges = [mask_of(rng.sample(range(n), k)) for _ in range(rng.randrange(1, 13))]
            if rng.randrange(3) == 0:
                edges += [edges[0]] * rng.randrange(1, 4)
            run(n, edges, k)
            enlarged = [e | rng.randrange(1 << n) for e in edges]
            assert exact_cover(n, enlarged) <= exact_cover(n, edges)
        # Indexed pairs on four edges, with all possible admissible pair
        # multiplicities through three. Fill unoccupied positions privately.
        for multiplicities in product(range(4), repeat=6):
            edges = [0] * 4
            at = 0
            for (u, v), amount in zip(combinations(range(4), 2), multiplicities):
                block = ((1 << amount) - 1) << at
                edges[u] |= block
                edges[v] |= block
                at += amount
            if any(e.bit_count() > k for e in edges):
                continue
            for j, edge in enumerate(edges):
                remaining = k - edge.bit_count()
                edges[j] |= ((1 << remaining) - 1) << at
                at += remaining
            run(at, edges, k)
        # All positive degree sequences of the three-block triangle with a
        # singleton part, when its three indexed edges have the required size.
        for a, b, c in product(range(1, k), repeat=3):
            extras = (k-a-b, k-a-c, k-b-c)
            if min(extras) < 0:
                continue
            at = 0
            blocks = []
            for s in (a, b, c, *extras):
                blocks.append(((1 << s) - 1) << at)
                at += s
            x, y, z, p, q, r = blocks
            run(at, (x | y | p, x | z | q, y | z | r), k)
    for p, k in [(11, 5), (13, 6)]:
        base = set((x * x) % p for x in range(1, p))
        H = tuple(mask_of((v + i) % p for v in base) for i in range(p))
        dual = tuple(mask_of(j for j, e in enumerate(H) if (e >> x) & 1) for x in range(p))
        assert exact_cover(p, H) == exact_cover(p, dual) == 4
        run(p, H, k)
        assert exact_cover(2*p, H + tuple(e << p for e in dual)) == 8
    for k in (5, 6):
        disjoint = ((1 << k) - 1, ((1 << k) - 1) << k)
        run(2*k+3, disjoint * 2, k)
    exercise_designs(rng, ctr)
    exercise_graphs(ctr)
    print(f"Small uniform instances={instances}; concrete branch and graph checks={ctr}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all exact checks execute.")
    check_algebra()
    stress()
    print("PASS")
