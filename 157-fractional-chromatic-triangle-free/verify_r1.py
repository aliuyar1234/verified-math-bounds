#!/usr/bin/env python3
"""Exact numerical certificate and independent finite-graph tests for R1_REPORT.md."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import lcm
from random import Random
from time import perf_counter

if not __debug__:
    raise RuntimeError("Run this verifier without -O so that all assertions execute.")

# Each entry represents an exact upper bound in units of 1/10000.
CAPS = (34516, 38713, 42674, 46454, 50087, 53600, 57010, 60332,
        63577, 66754, 69870, 72931, 75942)
DEPTH = 28
SHARP_CAPS = {4: F(8018, 2323), 5: F(31899, 8240)}


@cache
def f_interval(d):
    # log(d) = 2 atanh((d-1)/(d+1)). Bound the positive tail geometrically.
    z = F(d - 1, d + 1)
    terms = 128
    low = 2 * sum(z**(2*j + 1) / (2*j + 1) for j in range(terms))
    tail = 2 * z**(2*terms + 1) / ((2*terms + 1) * (1-z*z))
    return tuple((1-d+d*log_d) / (d-1)**2 for log_d in (low, low+tail))


def moment(d):
    child = {s: F(0) for s in range(3, DEPTH)}
    for k in range(DEPTH-1, 3, -1):
        parent = {}
        for s in range(3, k):
            inside = k-1
            total = d*k-(d-1)*s-2
            assert total >= inside >= 0 and child[s] >= child[s+1] >= 0
            parent[s] = (1 + inside*child[s] + (total-inside)*child[s+1]) / (k*d)
        assert all(parent[s] >= parent[s+1] for s in range(3, k-1))
        child = parent
    return child[3]


def verify_constants():
    for d, cap_units in enumerate(CAPS, 4):
        t = moment(d)
        lo, hi = f_interval(d)
        prev_lo, _ = f_interval(d-1)
        # d(d-1)D(d,1) = 1+d(d-1)f(d-1)-(d^2+1)f(d).
        curvature = 1+d*(d-1)*prev_lo-(d*d+1)*hi
        certified = lo+t*curvature
        cap = F(cap_units, 10000)
        assert curvature > 0 and 1/certified < cap < F(d+3, 2)
        if d >= 5:
            assert cap < 1/hi < 1/lo < F(d+3, 2)
        else:
            assert hi < F(2, 7)
            assert lo+curvature/(4*d) > F(25, 87)
        if d in SHARP_CAPS:
            assert 1/certified < SHARP_CAPS[d] < cap
        print(f"d={d:2d}  chi_f <= {SHARP_CAPS.get(d, cap)}")



def verify_short_certificate():
    # 512 rational functions, with just the initial quartic path monomial.
    n = 512
    h = remainder = F(0)
    for j in range(1, n):
        t = F(j, n)
        denominator = 1+3*t
        h += (1-t)/denominator
        remainder += (1-t)*t*t/(denominator**2*(denominator-t))
    assert (h + F(3,4)*remainder)/n > F(100,349)

    # Cleared identity A'_x(t)=K_x(t). Both sides have degree at most two
    # in either variable. The grid establishes the polynomial identity.
    for x, t in product(map(F, range(1,5)), map(F, range(4))):
        num = t*(1+x-t)
        den = 1-t+t*x
        assert (1+x-2*t)*den-num*(x-1) == (1-t)*((1+x)*(1-t)+2*x*t)
    print("short rational certificate, d=4  chi_f <= 349/100")


def multiply(a, b):
    out = [F(0)] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def power(a, k):
    out = [F(1)]
    for _ in range(k):
        out = multiply(out, a)
    return out


def verify_girth():
    q = [F(1), -F(1)]
    for _ in range(2):
        q = [F(1)] + [-x/(i+1) for i, x in enumerate(power(q, 3))]
    marginal = sum(x/(i+1) for i, x in enumerate(power(q, 4)))
    assert marginal == F(50140097512491670794133, 162701549018239795200000)
    assert 1/marginal < F(649, 200) < F(17, 5)
    print(f"girth >= 7, d=4  chi_f <= {1/marginal}")


def verify_identities():
    # Clearing denominators, the Shearer ODE is a polynomial identity in
    # x and L=log(x), of degrees at most 4 and 1. This grid is unisolvent.
    for x, log_x in product(map(F, range(2, 7)), [F(0), F(1)]):
        n = 1-x+x*log_x
        # The derivative of the numerator 1-x+x log(x) is log(x).
        deriv = log_x*(x-1)-2*n
        assert x*(x-1)*deriv + (x+1)*n*(x-1) == (x-1)**3
    # Reduced kernel remainder identity, polynomial degree at most two.
    for u, h in product(map(F, range(1, 5)), map(F, range(4))):
        assert u*u - u*(u-h) - h*(u-h) == h*h


def graph(n, edges):
    adj = [0]*n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return tuple(adj)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def check_graph(adj, d):
    assert max(map(int.bit_count, adj), default=0) <= d
    for v, neighbors in enumerate(adj):
        assert neighbors < 1 << len(adj) and not (neighbors >> v & 1)
        for u in bits(neighbors):
            assert adj[u] >> v & 1 and not (neighbors & adj[u])


def mycielski(adj):
    n = len(adj)
    edges = [(u, v) for u, row in enumerate(adj) for v in bits(row) if u < v]
    crosses = [(u, n+v) for u, row in enumerate(adj) for v in bits(row)]
    return graph(2*n+1, edges + crosses + [(n+v, 2*n) for v in range(n)])


def cycle(n):
    return graph(n, ((i, (i+1) % n) for i in range(n)))


def fixtures():
    ramsey = graph(13, ((i, (i+j) % 13) for i in range(13) for j in (1, 5)))
    rows = ((1,4,6,9), (2,5,7), (3,6,8), (4,7,9), (5,8), (10,11),
            (10,11), (8,11), (10,), (10,11))
    chvatal = graph(12, ((i,j) for i, row in enumerate(rows) for j in row))
    clebsch = graph(16, ((i, i^s) for i in range(16) for s in (1,2,4,8,15)))
    return [
        ("Ramsey C13(1,5)", ramsey, 4, 4),
        ("Chvatal", chvatal, 4, 4),
        ("K4,4", graph(8, product(range(4), range(4,8))), 4, 4),
        ("Mycielski(K2)", mycielski(graph(2, [(0,1)])), 2, 2),
        ("Mycielski(C4)", mycielski(cycle(4)), 4, 4),
        ("Grotzsch = Mycielski(C5)", mycielski(cycle(5)), 5, 5),
        ("Clebsch", clebsch, 5, 5),
    ]


def mwis(adj, weights):
    """Exhaustive include/exclude DP, using integer units of the common denominator."""
    denominator = lcm(*(w.denominator for w in weights))
    scaled = [int(w*denominator) for w in weights]

    @cache
    def solve(mask):
        if not mask:
            return 0
        bit = mask & -mask
        v = bit.bit_length()-1
        rest = mask ^ bit
        return max(solve(rest), scaled[v]+solve(rest & ~adj[v]))

    ans = F(solve(sum(1 << v for v,w in enumerate(scaled) if w)), denominator)
    solve.cache_clear()
    return ans


def compare(adj, weights, d):
    best = mwis(adj, weights)
    assert best * SHARP_CAPS[max(4, d)] >= sum(weights)
    return best


def profiles(n, rng):
    for i in range(n):
        yield [10**24 if j == i else 0 for j in range(n)]
    for _ in range(8):
        yield [rng.choice([0, 0, 1, 2, 5, 10**18]) for _ in range(n)]
        yield [F(rng.randrange(21), rng.randrange(1, 12)) for _ in range(n)]


def local_checks(adj, d):
    """Cross-check the drift cancellation and path counting at exact sample states."""
    a = [F((v*5+3) % 11, 11) for v in range(len(adj))]  # includes deleted vertices
    b = [sum((a[u] for u in bits(row)), F(0)) for row in adj]
    for v, row in enumerate(adj):
        if not a[v] or not b[v]:
            continue
        x = b[v]/a[v]
        derivative = sum(a[y]*b[y] for y in bits(row))/a[v] - x*b[v]
        lost = F(0)
        t = F(3, 7)
        def remainder(x, r):
            u = 1-t+t*x
            return (1-t)*(t*r)**2 / (u*u*(u-t*r))
        for z in range(len(adj)):
            if z == v or row >> z & 1:
                continue
            common = list(bits(row & adj[z]))
            shares = [a[y]/a[v] for y in common]
            lost += a[z]*sum(shares)
            pieces = sum(remainder(x, r) for r in shares)
            assert remainder(x, sum(shares)) >= pieces
            assert pieces >= sum(a[v]*a[y]**2*remainder(d, F(1)) for y in common)
        assert derivative-lost == x*(a[v]-b[v])
    if not adj or any(row.bit_count() != d for row in adj):
        return
    for v in range(len(adj)):
        for y in bits(adj[v]):
            for z in bits(adj[y] & ~(1 << v)):
                S = {v,y,z}
                m = {v: 1, y: 2, z: 1}
                # Include one extension beyond the original path as well.
                for j in [None, *bits(adj[v] | adj[y] | adj[z])]:
                    exps = m.copy()
                    if j is not None:
                        exps[j] = exps.get(j, 0)+1
                    support = set(exps) if j is not None else S
                    closed = support.union(*(set(bits(adj[i])) for i in support))
                    k, s = sum(exps.values()), len(support)
                    coeff = {i: sum(exps[u] for u in support if adj[i] >> u & 1)-1
                             for i in closed}
                    assert min(coeff.values()) >= 0
                    assert sum(coeff.values()) == d*k-len(closed) >= d*k-(d-1)*s-2
                    assert sum(coeff[i] for i in support) >= k-1



def polynomial_check(adj, d):
    """Expand (5) at small depth, then differentiate and delete independently."""
    n = len(adj)
    y = next(bits(adj[0]))
    z = next(bits(adj[y] & ~1))
    initial = tuple(2 if i == y else int(i in (0, z)) for i in range(n))

    @cache
    def expand(m):
        k = sum(m)
        if k == 7:
            return {}
        coeffs = defaultdict(F)
        coeffs[m] = F(1, d*k)
        support = {i for i in range(n) if m[i]}
        closed = support.union(*(set(bits(adj[i])) for i in support))
        for j in closed:
            c = sum(m[i] for i in bits(adj[j]))-1
            if c > 0:
                child = list(m)
                child[j] += 1
                for exps, coeff in expand(tuple(child)).items():
                    coeffs[exps] += c*coeff/(d*k)
        return dict(coeffs)

    poly = expand(initial)
    assert all(c > 0 and exps[0] and exps[y] >= 2 and exps[z] for exps,c in poly.items())

    def monomial(exps, a):
        value = F(1)
        for i, exponent in enumerate(exps):
            if exponent:
                value *= a[i]**exponent
        return value

    def evaluate(a):
        return sum(c*monomial(exps,a) for exps,c in poly.items())

    for a in ([F(1)]*n, [F((i+2)%8, 8) for i in range(n)]):
        b = [sum(a[i] for i in bits(row)) for row in adj]
        drift = sum(c*monomial(exps,a)*sum(k*(b[i]-d) for i,k in enumerate(exps))
                    for exps,c in poly.items())
        current = evaluate(a)
        jumps = F(0)
        for j in range(n):
            deleted = adj[j] | (1 << j)
            after = [F(0) if deleted >> i & 1 else a[i] for i in range(n)]
            jumps += a[j]*(evaluate(after)-current)
        assert drift+jumps >= -monomial(initial,a)
    expand.cache_clear()


def exhaustive():
    # All labeled six-vertex graphs, all binary weight profiles. The maximum
    # for each profile is its induced independence number, obtained by DP.
    n = 6
    edges = list(combinations(range(n), 2))
    graphs = cases = four = five = 0
    for edge_mask in range(1 << len(edges)):
        adj = graph(n, (edges[i] for i in bits(edge_mask)))
        if any(adj[u] & adj[v] for u,v in edges if adj[u] >> v & 1):
            continue
        d = max(map(int.bit_count, adj))
        four += d <= 4
        five += d == 5
        cap = SHARP_CAPS[max(4, d)]
        alpha = [0]*(1 << n)
        for mask in range(1, 1 << n):
            bit = mask & -mask
            u = bit.bit_length()-1
            rest = mask ^ bit
            alpha[mask] = max(alpha[rest], 1+alpha[rest & ~adj[u]])
            assert cap.numerator*alpha[mask] >= cap.denominator*mask.bit_count()
        graphs += 1
        cases += 1 << n
    assert (graphs, four, five) == (5789, 5783, 6)
    return graphs, cases


def sampled_graph(n, d, rng):
    edges = list(combinations(range(n), 2))
    rng.shuffle(edges)
    rows = [0]*n
    for u, v in edges:
        if rows[u].bit_count() >= d or rows[v].bit_count() >= d or rows[u] & rows[v]:
            continue
        rows[u] |= 1 << v
        rows[v] |= 1 << u
    return tuple(rows)


def graph_checks():
    rng = Random(157)
    named_tests = 0
    for name, adj, d, alpha in fixtures():
        check_graph(adj, d)
        assert max(map(int.bit_count, adj)) == d
        assert compare(adj, [1]*len(adj), d) == alpha
        local_checks(adj, d)
        if d >= 4 and all(row.bit_count() == d for row in adj):
            polynomial_check(adj, d)
        named_tests += 1
        for w in profiles(len(adj), rng):
            compare(adj, w, d)
            named_tests += 1
        if name.startswith("Grotzsch"):
            assert compare(adj, [3]*5+[2]*5+[4], d) == 10
            named_tests += 1
    graphs, cases = exhaustive()
    print(f"{graphs} labeled triangle-free graphs on 6 vertices, {cases} binary profiles")
    seen = set()
    for d in (4,5):
        target = len(seen)+1500
        while len(seen) < target:
            n = rng.randrange(10, 19)
            adj = sampled_graph(n, d, rng)
            actual_d = max(map(int.bit_count, adj))
            if actual_d != d or adj in seen:
                continue
            seen.add(adj)
            check_graph(adj, d)
            compare(adj, [F(rng.randrange(30), rng.randrange(1,8)) for _ in range(n)], actual_d)
            compare(adj, [rng.choice([0,0,1,3,7,10**18]) for _ in range(n)], actual_d)
    assert len(seen) == 3000
    print(f"{len(seen)} additional distinct labeled graphs, 6000 weighted profiles")
    print(f"{named_tests} named-graph weighted checks")


if __name__ == "__main__":
    start = perf_counter()
    verify_identities()
    verify_constants()
    verify_short_certificate()
    verify_girth()
    graph_checks()
    print(f"Elapsed {perf_counter()-start:.2f} seconds")
    print("PASS")
