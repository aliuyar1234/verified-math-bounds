#!/usr/bin/env python3
"""Track 164, Round 2. Run with python3 -B verify_r2.py.

All numeric tests are rational/integer inequalities. The exact toy probability
spaces and graph regressions are separate from the proof for arbitrary order.
No external packages, filesystem writes, network calls or floating point math.
"""
import itertools as it
import sys
from collections import Counter, deque
from fractions import Fraction as Q
from math import comb, factorial
from functools import lru_cache

if not __debug__:
    raise SystemExit("Assertions are the certificate. Run without -O.")


@lru_cache(maxsize=None)
def t(n):
    return Q(10) ** n


tau, r, a, E, eps, P, delta, f, eta, xi, b, h = (
    t(-k) for k in (6, 18, 40, 150, 180, 200, 590, 700, 900, 4000, 12500, 16000)
)
F, lam, I, M = 10**50000, 2 * 10**35, 60000, 10**20000
L, K = 10000, 1000
D = 10**120000
j0 = Q(1, D)
C = t(-90000)   # any cost <= exp(-C*D) suffices
Ep = t(-100)
u = t(-5600)
B = t(1500)
p0 = f/2
d0 = (1+eta)*h/p0
beta_s, beta_e = t(-50), t(-30)


def probability_checks():
    # 2 < e < 3, 10 < e^3, log 2 > 1/2 follow by the series.
    assert 2 < sum(Q(1, factorial(i)) for i in range(5))
    assert 1+1+Q(1, 2)/(1-Q(1, 3)) < 3 < 4
    assert sum(Q(3**i, factorial(i)) for i in range(5)) > 10
    assert (P/h).denominator == ((1-f)/h).denominator == 1
    assert f-eta >= p0 and d0 < Q(1, 10)
    assert 2*700*3 < 5000
    assert C*D > 400*120000*3 and C*D > 400
    # Compare exponents with one factor D for constants <= D.
    assert 1/h < D and 4 < D and 80+1 < 300
    assert 80+1 < 400 and 14+3+1 < 40 and 14+12+1 < 80
    assert 28+12+1 < 80 and 6+1 < 12 and 20000*2**6 < D
    assert b <= beta_s <= beta_e <= t(-6)
    assert 2 < b*D and 2 <= 100
    # e^(2z) <= 1+2z+4z^2 <= 2 and likewise for the pair tilt.
    assert 1+4*beta_e+16*beta_e**2 < 2
    assert u < Q(1, 4)
    # Section 3.2, tolerance halved. Divide cost exponents by h*N.
    # N >= hD, and the sum of all additive weights is <= 2D^-59 < 1.
    projected = (u*xi/2-16*u*u*B)/2-4*b*B
    linear = u*xi/2-((u+4*u*u)*(1+2*b+4*b*b)-u)*B
    assert projected*h*h > 2*C and linear*h*h > 2*C
    assert 2 < C*D and 2*u < 1
    assert h*h/(200*F) > C
    # Sign-sensitive tails used with the other product spaces.
    assert xi*xi*h/4 > C and xi*h > C and t(-90) > C
    assert tau/4-8*r > C
    print("01  Local lemmas, projected and positive tails, scope counts     PASS")


def graph_parameter_checks():
    cut, small = t(-100), t(-160)
    assert (cut-j0)*(r-cut) > 2*eps
    assert 2*eps/(r-cut) < small and r > cut
    assert cut*(1-r-cut) > 2*eps and 2*eps/(1-r-cut) < small
    assert 2*eps+small < E
    assert 2*(1-r-small)-1 > Q(9, 10)
    assert 3/Q(9, 10) < 4 and 4*eps+small < r
    assert (1+small)-(1-r) < 2*r
    assert E/a**2 < tau and (1-tau)*(1+small)+r+E/a**2 < 1
    assert (2**(I+1)-2)/a < M
    assert (1-tau)*(1-3*small)-3*xi > 1-2*tau
    assert 1+small+j0+3*xi < 2
    assert 2*f+3*xi < 3*f
    assert tau + (tau+f)*(1+j0)+3*xi < 3*tau
    assert tau*(1-small)-3*xi-small > tau/2
    assert (tau+f)*(1+small+j0)+2*small+3*xi < 2*tau
    assert tau*(r-small)-3*xi > Q(9, 10)*r*tau
    print("02  Groups, endpoint reservations, timetable and degree bounds  PASS")


def injection_checks():
    assert 2*xi < p0*p0/2 and j0 < xi
    # (11), after dividing numerator and denominator by p^2,
    # monotone in 1/p, also for the first and last batches.
    assert (1+4*xi+xi/p0)/(1-2*xi/(p0*p0)) <= 1+eta
    assert d0*j0/(p0*p0-2*xi) < xi*h/10
    assert 20*d0 < B*h and 4*d0 < b/16
    assert (2*d0+4*d0**2)*4 < B*h
    assert 5*d0*d0*4 < xi*h
    assert 4/(p0*p0-2*xi) < B
    assert (3*xi+8*xi)/(p0*p0) < t(-100)
    assert (2*tau+f)*3*tau+2*t(-100) < 10*tau**2
    assert xi/F < xi
    # Conditional deletion probabilities and the survival recursion.
    assert d0+2*d0**2 < 2*d0
    assert (1-d0)**2 > 0 and (1+eta)*h < p0
    for p in (Q(1), 1-2*(1+eta)*P, 1-(1+eta)*(1-f-h), p0):
        d = (1+eta)*h/p
        assert p*(1-d) == p-(1+eta)*h
        assert d <= d0 and p >= p0
        assert (p*(1+4*xi)+xi)*h/(p*p-2*xi) <= d
        assert (1-d)**2 - (1-2*d-4*d*d) == 5*d*d
    print("03  Live cells, exact equalization, unused-column induction      PASS")


def contact_checks():
    # Unweighted tests summed over heavy and all light scales.
    assert 2*E + E/a + 10*xi/p0 < 2*Ep
    assert 2*E + E/a + 10*xi/f < 2*Ep
    # (12) compare the nonnegative coefficients of n/D and 1.
    assert 2*(1+xi+xi/p0)/(1-2*xi/(p0*p0)) < 10
    assert 2*(1+1)/(1-2*xi/(p0*p0)) < 50
    assert 2*(1+xi/f) < 10
    # Geometric series on all scales, including scales > I.
    z = Q(3, K)
    assert 2*z < 1
    assert 4*z**L/(a*(1-2*z)) < b/16
    assert 8*z**L/(2*r*(1-2*z)) < beta_e/16
    assert 10*K*(5000*(2*E+20*a*xi/f)+(f/delta)*(2*E+2*a)) < t(-100)
    assert 2*a*(L+1) < t(-34)
    assert (1/h+1)*a*Q(2, 2**I)*(L+I+1) < t(-100)
    assert Q(3*50000, lam) < t(-30) and lam*a < 1
    assert t(-30)+t(-34)+2*t(-100) < t(-29)
    assert 6*M/F < xi and 12*M/F < xi
    assert 8/(1-2*xi/(p0*p0)) < 1000
    assert 8/(1-2*xi/(p0*p0)) < 20
    # Bound exp(sum gamma) <= 1+g+g^2 and the product-test gap.
    g = 1000*lam*Ep*5000
    assert 0 < g < 1 and 2*(1+g+g*g) < 3
    assert (1-h/200)*(3+h)-3 > h/2
    assert 2*(20*Ep*5000+xi+20*f*Ep/delta+t(-90)) < t(-80)
    for i in (0, 1, 17, 127, I-1, I, I+1, 2*I):
        for m in (0, 1, 999, 10**45):
            for frac in (Q(0), Q(1, 2), 1-t(-100)):
                w = Q(m+frac)/K
                ell = L+i+int(K*w)
                assert ell >= K*w and ell >= L+i and ell <= L+i+K*w
                assert Q(3*w, ell) <= z
    print("04  Light increments, infinite tails, vetoes and weighted tests PASS")


def repeat_checks():
    # l >= 0.9 eps D^2. The worst ratio of pairs destroyed is at the minimum l.
    assert 2*(Q(9, 10)*eps*(1-2*E/a**2)-(E/a**2)*(eps/10+j0)) > eps
    p = 1-(1+eta)*2*P
    assert p*p-2*xi > Q(1, 2)
    assert 1+j0-p*p+xi < 6*P and (1+eta)/p <= 2
    assert 2*(4+16*h) < 10 and 6*h/P < Q(1, 3) and 10*P*h > C
    first = 2*xi*P + P*(32*P+4*h+xi+50*P)
    old = 2*P*(10*P+xi)
    assert first+old < 500*P*P
    assert eps - 2*xi > eps/2
    assert (eps*P/2 - 2*(500*P**2+xi))/2 > eps*P/5
    assert eps*P/5-xi > eps*P/10
    assert (tau-E/a**2)*eps/10 - 4*xi > delta
    assert eps*P*P/10-4*xi > delta
    assert 12*f/delta < beta_s/16
    assert t(-60)/2-12*f/delta > C
    print("05  Repeat supply, same-step losses and residual sparse lists   PASS")


def final_checks():
    assert 2*10**3*t(-80)/tau == 2*t(-71)
    loss = t(-29)+2*t(-160)+t(-60)+t(60)*E
    assert Q(9, 10)*r*tau-loss > r*tau/2
    assert 4/(r*tau)*(2*10**3*E/tau+4*t(-71)+t(-60)) < beta_e/16
    assert t(-34)/4-8*t(-71)/(r*tau) > C
    assert 4*r*(L+1)+8*K*E/(r*tau) < t(-12)
    assert tau/2-2*10**3*E/tau > tau/3
    assert tau/3-j0 > tau/4
    assert 2*r+2*(t(-60)+t(-34)) < tau/300
    assert Q(2, 1000)*tau+t(-12)+t(-60)+t(-34) < tau/300
    R = Q(11, 10)
    assert R**2/100+R**4*4*(2*r+20*tau**2)/tau < R-1
    print("06  Exceptional columns and all ordinary permutation budgets   PASS")


def prod(xs):
    ans = 1
    for x in xs:
        ans *= x
    return ans


def forcing_tests():
    # Projected-word forcing on every nonempty pair of allowed sets, using
    # non-uniform distributions. A disjoint label cannot lose its assigned value.
    laws = [(Q(1, 2), Q(1, 3), Q(1, 6)), (Q(2, 7), Q(1, 7), Q(4, 7))]
    states = list(it.product(range(3), repeat=2))
    masses = {s: prod(laws[i][c] for i, c in enumerate(s)) for s in states}
    for masks in it.product(range(1, 8), repeat=2):
        good = [{z for z in range(3) if mask >> z & 1} for mask in masks]
        norm = [sum(laws[i][z] for z in good[i]) for i in range(2)]
        images = Counter()
        for before in states:
            for after in it.product(*good):
                weight = masses[before]
                for i, (x, y) in enumerate(zip(before, after)):
                    if x in good[i]:
                        weight *= int(x == y)
                    else:
                        weight *= laws[i][y]/norm[i]
                if weight:
                    assert all(before[i] == after[i] for i in range(2) if before[i] in good[i])
                    images[after] += weight
        assert sum(images.values()) == 1
        assert images == {s: masses[s]/prod(norm) for s in it.product(*good)}
    # All one- and two-cell forcings on small squares. Relabeling rows lets
    # us prescribe the first rows without loss.
    for n in range(2, 7):
        for k in (1, 2):
            for target in it.permutations(range(n), k):
                images = Counter()
                for before in it.permutations(range(n)):
                    after = list(before)
                    for i, c in enumerate(target):
                        j = after.index(c)
                        after[i], after[j] = after[j], after[i]
                    assert tuple(after[:k]) == target
                    assert all(after[i] == before[i] for i in range(k, n) if before[i] not in target)
                    images[tuple(after)] += 1
                assert len(images) == factorial(n-k)
                assert set(images.values()) == {factorial(n)//factorial(n-k)}
    # A weighted product of sums of bin potentials. Each accepted trial
    # contributes to one color but can increase several bins of that color.
    # Enumerate literal subsets, independently comparing the factored upper bound.
    for n in (1, 2, 3, 4):
        tilt = Q(101, 100)
        weights = ((Q(1, 3), Q(2, 3)), (Q(3, 4), Q(1, 4)))
        qhit = [[Q(1, (i+2)*(c+1)) for i in range(n)] for c in range(2)]
        def increase(c, g, i):
            return Q(1+(c+g+i) % 4, 7)
        total, upper = Q(0), Q(0)
        for groups in it.product((-1, 0, 1), repeat=2):
            pref = prod(weights[c][g] for c, g in enumerate(groups) if g >= 0)
            upper += pref*prod(1+tilt*qhit[c][i]*increase(c, g, i)
                               for c, g in enumerate(groups) if g >= 0 for i in range(n))
            for pattern in it.product((-1, 0, 1), repeat=n):
                if any(c >= 0 and groups[c] < 0 for c in pattern):
                    continue
                total += pref*prod(tilt*qhit[c][i]*increase(c, groups[c], i)
                                   for i, c in enumerate(pattern) if c >= 0)
        assert total <= upper
    print("07  Nonuniform projection, permutation and product enumerations PASS")


def ticket_tests():
    # A trial has three alternatives, color death, ticket death and neither.
    # Enumerate two independent trials and both equalizing coins.
    distinct = 0
    pairs = [(Q(i, 8), Q(j, 8)) for i in range(4) for j in range(4) if i+j <= 4]
    for choices in it.product(pairs, repeat=2):
        d = Q(3, 4)
        survival = [prod(1-x[k] for x in choices) for k in (0, 1)]
        coins = [1-(1-d)/z for z in survival]
        assert all(0 <= z <= 1 for z in coins)
        marginal = [Q(0), Q(0)]
        joint = Q(0)
        for realizations in it.product(range(3), repeat=2):
            w = prod((x[0], x[1], 1-sum(x))[z] for x, z in zip(choices, realizations))
            for deaths in it.product(range(2), repeat=2):
                m = w*prod((1-p, p)[z] for p, z in zip(coins, deaths))
                live = [int(i not in realizations and not deaths[i]) for i in range(2)]
                for i in (0, 1):
                    marginal[i] += m*live[i]
                joint += m*prod(live)
        assert marginal == [1-d]*2
        assert joint == prod(1-sum(x) for x in choices)*prod(1-z for z in coins)
        assert 0 <= (1-d)**2 - joint <= sum(a1*a2 for a1, a2 in choices)
        distinct += int(joint != (1-d)**2)
    assert distinct
    # Negative association bound actually used in endpoint reservation.
    for n in range(1, 9):
        for k in range(n+1):
            supports = list(map(set, it.combinations(range(n), k)))
            for l in range(n+1):
                inside = set(range(l))
                prob = Q(sum(inside <= z for z in supports), len(supports))
                assert prob <= Q(k, n)**l
    print("08  Equalized coin spaces, strict joint bias and reservations  PASS", distinct)


class Generator:
    """A fixed integer stream for reproducible graph tests, never a proof input."""
    def __init__(self, x):
        self.x = x
    def draw(self, m):
        assert m > 0
        self.x = (6364136223846793005*self.x+1442695040888963407) % (1 << 64)
        return (self.x*m) >> 64
    def shuffle(self, seq):
        for i in range(len(seq)-1, 0, -1):
            j = self.draw(i+1)
            seq[i], seq[j] = seq[j], seq[i]


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        assert 0 <= x < y < n and y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)
    return adj


def regularize(n, edges):
    original = adjacency(n, edges)
    degree = max(map(len, original), default=0)
    if all(len(row) == degree for row in original):
        return n, set(edges), degree
    # Equivalent smaller regularization: 2D copies, one circulant bipartite
    # completion for every deficient original vertex.
    assert degree >= 1
    larger = {(x+j*n, y+j*n) for x, y in edges for j in range(2*degree)}
    for x, nb in enumerate(original):
        for i in range(degree):
            for offset in range(degree-len(nb)):
                larger.add((i*n+x, (degree+(i+offset) % degree)*n+x))
    m = 2*degree*n
    alladj = adjacency(m, larger)
    assert all(len(row) == degree for row in alladj)
    assert {e for e in larger if e[1] < n} == set(edges)
    return m, larger, degree


def vizing(n, edges, D0, rnd, stats):
    """Fan construction with one bichromatic path. Assertions check every step."""
    colors = {}
    stars = [{} for _ in range(n)]
    def put(x, y, c):
        e = edge(x, y)
        assert e not in colors and c not in stars[x] and c not in stars[y]
        colors[e] = c
        stars[x][c] = y
        stars[y][c] = x
    def remove(x, y):
        c = colors.pop(edge(x, y))
        end_y, end_x = stars[x].pop(c), stars[y].pop(c)
        assert end_y == y and end_x == x
        return c
    palette = set(range(D0+1))
    order = sorted(edges)
    rnd.shuffle(order)
    for count, (u, v) in enumerate(order):
        if rnd.draw(2):
            u, v = v, u
        direct = sorted(palette - stars[u].keys() - stars[v].keys())
        if direct:
            put(u, v, direct[rnd.draw(len(direct))])
            continue
        fan = [v]
        while True:
            nxt = [x for c, x in stars[u].items() if c not in stars[fan[-1]] and x not in fan]
            if not nxt:
                break
            fan.append(nxt[rnd.draw(len(nxt))])
        assert all(colors[edge(u, y)] not in stars[x] for x, y in zip(fan, fan[1:]))
        alpha = min(palette - stars[u].keys())
        beta = min(palette - stars[fan[-1]].keys())
        stop = len(fan)-1
        if beta in stars[u]:
            pos = fan.index(stars[u][beta])
            assert pos > 0 and beta not in stars[fan[pos-1]]
            path = [u]
            c = beta
            while c in stars[path[-1]]:
                nxt = stars[path[-1]][c]
                assert nxt not in path
                path.append(nxt)
                c = alpha if c == beta else beta
            assert path[1] == fan[pos]
            old = [remove(x, y) for x, y in zip(path, path[1:])]
            for x, y, color in zip(path, path[1:], old):
                put(x, y, alpha if color == beta else beta)
            if path[-1] != fan[pos-1]:
                stop = pos-1
                stats['prefix'] += 1
            else:
                stats['whole'] += 1
                assert alpha not in stars[fan[pos-1]]
            stats['paths'] += 1
            stats['longest'] = max(stats['longest'], len(path)-1)
        assert beta not in stars[u] and beta not in stars[fan[stop]]
        for x, y in zip(fan[:stop], fan[1:stop+1]):
            color = remove(u, y)
            put(u, x, color)
        put(u, fan[stop], beta)
        assert len(colors) == count+1
        stats['fans'] += 1
    assert set(colors) == set(edges)
    return colors


def involutions(adj, coloring, D0):
    q = D0+1
    g = []
    inv = []
    for v, neighbors in enumerate(adj):
        assert len(neighbors) == D0
        row = {coloring[edge(v, x)]: x for x in neighbors}
        assert len(row) == D0
        (missing,) = set(range(q))-row.keys()
        row[missing] = v
        assert set(row) == set(range(q)) and set(row.values()) == neighbors | {v}
        g.append([row[c] for c in range(q)])
        inv.append({w: c for c, w in row.items()})
    for v in range(len(adj)):
        for c, y in enumerate(g[v]):
            assert g[y][c] == v
            assert inv[y][v] == c
    return g, inv


def two_injections(adj, g, rnd, stats):
    """Finite search for the precise strong assertion. The large-D proof uses
    the batch estimates instead of this search. Loops consume slots here too."""
    n, q = len(adj), len(g[0])
    todo = set(range(n))
    chosen = [-1]*n
    load = [0]*n
    order = list(range(n))
    rnd.shuffle(order)
    priority = {x: i for i, x in enumerate(order)}
    def solve():
        if not todo:
            return True
        options, key, v = None, None, None
        for x in todo:
            seen = {chosen[y] for y in adj[x]} - {-1}
            avail = [c for c in range(q) if c not in seen and load[g[x][c]] < 2]
            if not avail:
                return False
            now = (len(avail), -len(seen), priority[x])
            if key is None or now < key:
                key, options, v = now, avail, x
        todo.remove(v)
        rnd.shuffle(options)
        options.sort(key=lambda c: load[g[v][c]])
        for c in options:
            chosen[v] = c
            load[g[v][c]] += 1
            if solve():
                return True
            stats['backtracks'] += 1
            load[g[v][c]] -= 1
            chosen[v] = -1
        todo.add(v)
        return False
    assert solve()
    used = [set(), set()]
    stages = []
    for v, c in enumerate(chosen):
        assert c >= 0 and all(chosen[x] != c for x in adj[v])
        dest = g[v][c]
        j = int(dest in used[0])
        assert dest not in used[j]
        stages.append(j)
        used[j].add(dest)
        stats['loops'] += int(dest == v)
    assert sum(map(len, used)) == n and max(load) <= 2
    stats['second'] += len(used[1])
    return chosen, stages


def repair(adj, edges, colors, choice, stages, g, stats):
    n, q = len(adj), len(g[0])
    fire = {edge(v, g[v][c]) for v, c in enumerate(choice) if g[v][c] != v}
    rejects = {e for e in edges if colors[e] in (choice[e[0]], choice[e[1]])}
    assert fire == rejects
    dests = [set(), set()]
    out = Counter()
    inn = Counter()
    for x, c in enumerate(choice):
        y = g[x][c]
        assert y not in dests[stages[x]]
        dests[stages[x]].add(y)
        if x != y:
            out[x] += 1
            inn[y] += 1
    R = adjacency(n, rejects)
    assert all(len(R[x]) == inn[x]+out[x] <= 3 and inn[x] <= 2 and out[x] <= 1
               for x in range(n))
    stats['degree3'] += sum(len(s) == 3 for s in R)
    return finish_blanks(n, edges, colors, rejects, q, 3, stats)


def finish_blanks(n, edges, colors, rejects, q, fresh_count, stats, labels=None):
    R = adjacency(n, rejects)
    assert fresh_count >= 3 and max(map(len, R), default=0) <= fresh_count
    # A vertex labeled by a repair color has no outgoing blank. Verify
    # independently there is at most one per component and it lies in a tree.
    protected = {x for x in range(n) if labels is not None and labels[x] >= q}
    if protected:
        comp = Components(range(n))
        for x,y in rejects:
            comp.join(x,y)
        roots = [comp.find(x) for x in protected]
        assert len(set(roots)) == len(roots)
        sizes = Counter(comp.find(x) for x in range(n))
        counts = Counter(comp.find(x) for x,y in rejects)
        for x in protected:
            assert counts[comp.find(x)] == sizes[comp.find(x)]-1
            assert len(R[x]) <= fresh_count-1
            stats['protected'] += 1
            stats['protected_two'] += int(len(R[x]) == 2)
    # Strip leaves except at prescribed roots. Remaining edges form cycles.
    # Reverse the stripping order to color tree edges after the cycles.
    todo = deque(x for x in range(n) if len(R[x]) == 1 and x not in protected)
    peeled = []
    while todo:
        x = todo.popleft()
        if not R[x]:
            continue
        assert len(R[x]) == 1
        y = R[x].pop()
        R[y].remove(x)
        peeled.append((x, y))
        if len(R[y]) == 1 and y not in protected:
            todo.append(y)
    assert all(len(row) in (0, 2) for row in R)
    fresh = set(range(q, q+fresh_count))
    new = {e: c for e, c in colors.items() if e not in rejects}
    used = [{labels[x]} if x in protected else set() for x in range(n)]
    def assign(x, y, c):
        assert c in fresh-used[x]-used[y] and edge(x, y) not in new
        new[edge(x, y)] = c
        used[x].add(c)
        used[y].add(c)
    for start in range(n):
        if not R[start]:
            continue
        cycle = [start]
        while True:
            x = cycle[-1]
            y = min(R[x])
            R[x].remove(y)
            R[y].remove(x)
            if y == start:
                break
            assert y not in cycle
            cycle.append(y)
        assert len(cycle) >= 3
        stats['odd' if len(cycle) % 2 else 'even'] += 1
        for j, x in enumerate(cycle):
            c = 2 if j+1 == len(cycle) and len(cycle) % 2 else j % 2
            assign(x, cycle[(j+1) % len(cycle)], q+c)
    for x, y in reversed(peeled):
        assert not used[x] and len(used[y]) < fresh_count
        assign(x, y, min(fresh-used[y]))
    assert set(new) == set(edges)
    return new


def check_total(n, edges, vertex, edgecolor, allowed):
    # Independent end-to-end checker, including for the restricted original graph.
    assert len(vertex) == n and set(edgecolor) == set(edges)
    seen = [{c} for c in vertex]
    assert all(0 <= c < allowed for c in vertex)
    for x, y in edges:
        c = edgecolor[x, y]
        assert vertex[x] != vertex[y] and 0 <= c < allowed
        for z in (x, y):
            assert c not in seen[z]
            seen[z].add(c)


def process_test(adj, g, inv, rnd, stats):
    """Run a finite, exactly equalized batch process on a prefix. It uses
    the actual maximum hazard. The tiny asymptotic timetable is not simulated.
    Enumerate the joint color/ticket probabilities for every still-live cell."""
    n, q = len(adj), len(g[0])
    if q <= 2 or n < 4:
        return
    order = list(range(n))
    rnd.shuffle(order)
    tickets = [True]*n
    A = [set(range(q)) for _ in adj]
    chosen = {}
    pending = set(order)
    for j in range(0, min(n//2, 8), 2):
        X = order[j:j+2]
        future = sorted(pending-set(X))
        opts = {x: [c for c in sorted(A[x]) if tickets[g[x][c]]] for x in X}
        if not all(opts.values()):
            break
        # Each entry below is a list of independent removal probabilities,
        # one per sender, with a possible collision across the two lists.
        def risk(x, c):
            return Q(int(c in opts[x]), len(opts[x]))
        rows = {(v, c): [risk(x, c) if x in adj[v] else Q(0) for x in X]
                for v in future for c in A[v]}
        cols = {y: [risk(x, inv[y][x]) if x in inv[y] else Q(0) for x in X]
                for y, live in enumerate(tickets) if live}
        def survival(v):
            return prod(1-z for z in v)
        d = max((1-survival(v) for v in it.chain(rows.values(), cols.values())), default=Q(0))
        if d >= 1:
            break
        def coin(v):
            p = 1-(1-d)/survival(v)
            assert 0 <= p <= 1 and survival(v)*(1-p) == 1-d
            return p
        ca = {k: coin(v) for k, v in rows.items()}
        ce = {k: coin(v) for k, v in cols.items()}
        for (v, c), row in rows.items():
            y = g[v][c]
            if y not in cols:
                continue
            col = cols[y]
            both = Q(1)
            for x, alpha, gamma in zip(X, row, col):
                deathsA = {z for z in opts[x] if z == c and x in adj[v]}
                deathsE = {z for z in opts[x] if g[x][z] == y}
                assert not deathsA & deathsE
                actual = Q(len(set(opts[x])-deathsA-deathsE), len(opts[x]))
                assert actual == 1-alpha-gamma
                both *= actual
                stats['shared'] += int(alpha*gamma > 0)
            joint = both*(1-ca[v, c])*(1-ce[y])
            assert 0 <= (1-d)**2-joint <= sum(z*w for z, w in zip(row, col))
            stats['cells'] += 1
        # On the small instance choose the first feasible proposal in random order.
        proposals = list(it.product(*(opts[x] for x in X)))
        rnd.shuffle(proposals)
        ok = None
        for choices in proposals:
            if len({g[x][c] for x, c in zip(X, choices)}) != len(X):
                continue
            if any(u in adj[v] and a0 == b0 for (u, a0), (v, b0)
                   in it.combinations(zip(X, choices), 2)):
                continue
            ok = dict(zip(X, choices))
            break
        if ok is None:
            break
        def fires(p):
            return rnd.draw(p.denominator) < p.numerator
        for (v, c), prob in ca.items():
            if fires(prob) or any(x in adj[v] and z == c for x, z in ok.items()):
                A[v].remove(c)
        for y, prob in ce.items():
            if fires(prob) or any(g[x][z] == y for x, z in ok.items()):
                tickets[y] = False
        pending.difference_update(X)
        chosen.update(ok)
        assert all(not tickets[g[x][c]] for x, c in chosen.items())
        assert len({g[x][c] for x, c in chosen.items()}) == len(chosen)
        assert all(c != chosen.get(z) for x, c in chosen.items() for z in adj[x])
        assert all(all(chosen.get(x) not in A[v] for x in adj[v]) for v in pending)
        stats['batches'] += 1


def clique(n):
    return set(it.combinations(range(n), 2))


def bipartite(x, y):
    return {(i, x+j) for i in range(x) for j in range(y)}


def power(n, j):
    return {edge(x, (x+k) % n) for x in range(n) for k in range(1, j+1)}


def union(n, left, right):
    return set(left) | {(x+n, y+n) for x, y in right}


def regular(n, degree, rnd):
    assert degree < n and n*degree % 2 == 0
    es = power(n, degree//2)
    if degree % 2:
        es |= {edge(x, x+n//2) for x in range(n//2)}
    # Degree-preserving switches.
    pool = sorted(es)
    for _ in range(8*len(pool)):
        i, j = rnd.draw(len(pool)), rnd.draw(len(pool))
        x, y = pool[i]
        u, v = pool[j]
        if len({x, y, u, v}) < 4:
            continue
        if rnd.draw(2):
            u, v = v, u
        left, right = edge(x, u), edge(y, v)
        if left in es or right in es:
            continue
        es.remove(pool[i])
        es.remove(pool[j])
        es.update((left, right))
        pool[i], pool[j] = left, right
    assert all(len(s) == degree for s in adjacency(n, es))
    return es


def row_tests(rnd, stats):
    # Two almost-cliques joined by matching edges. Each is one vertex larger
    # than q. Two missing adjacencies at each vertex permit a reserved pair.
    for size in (6, 8, 10, 12):
        n = 2*size
        inside = clique(size)-power(size, 1)
        edges = union(size, inside, inside) | {(x, x+size) for x in range(size)}
        adj = adjacency(n, edges)
        degree = size-2
        q = degree+1
        coloring = vizing(n, edges, degree, rnd, stats)
        g, inv = involutions(adj, coloring, degree)
        rows = [[(start, start+1)]+[(x,) for x in range(start+2, start+size)]
                for start in (0, size)]
        assert all(len(group) == q for group in rows)
        # Fix early singleton rows and finish the other rows as two permutations.
        tasks = []
        for off in range(1, q):
            for i in range(2):
                tasks.append((0 if off % 2 else 1, i, rows[i][off]))
        tasks += [(1, i, rows[i][0]) for i in range(2)]
        tasks.sort(key=lambda t0: (t0[0], -len(t0[2])))
        labels = [-1]*n
        stage = [-1]*n
        used = [set(), set()]
        occupied = [set(), set()]
        def visit(j):
            if j == len(tasks):
                return True
            phase, group, row = tasks[j]
            options = sorted(set(range(q))-used[group])
            for c in options:
                targets = {g[x][c] for x in row}
                assert len(targets) == len(row)
                if targets & occupied[phase]:
                    continue
                if any(labels[y] == c for x in row for y in adj[x]):
                    continue
                used[group].add(c)
                occupied[phase].update(targets)
                for x in row:
                    labels[x], stage[x] = c, phase
                if visit(j+1):
                    return True
                used[group].remove(c)
                occupied[phase].difference_update(targets)
                for x in row:
                    labels[x] = stage[x] = -1
            return False
        assert visit(0)
        assert all(len(s) == q for s in used)
        U = {v for v in range(n) if stage[v] == 1}
        # Test the exact unused-color identity behind (16) and (18).
        # The timetable constants of the theorem are not imposed on tiny graphs.
        for center in range(n):
            Qset = U & set(inv[center])
            selected = []
            unused = []
            for x in Qset:
                c = inv[center][x]
                group = x//size
                selected.extend((z, c) for z in range(group*size, (group+1)*size)
                                if stage[z] == 0 and labels[z] == c)
                if not any(stage[z] == 0 and labels[z] == c
                           for z in range(group*size, (group+1)*size)):
                    unused.append(x)
            assert len(selected)+len(unused) == len(Qset)
            assert len(selected) == len(set(selected))
            assert all(x in unused for x in Qset if g[x][labels[x]] == center)
        total = repair(adj, edges, coloring, labels, stage, g, stats)
        check_total(n, edges, labels, total, degree+4)
    print("09  Paired rows, simultaneous group completions and edge targets PASS")


def graph_suite(rnd, stats):
    named = [
        ("empty", 0, set()), ("isolates", 5, set()),
        ("K8", 8, clique(8)), ("K7,7", 14, bipartite(7, 7)),
        ("K8,8", 16, bipartite(8, 8)), ("K11", 11, clique(11)),
        ("K12", 12, clique(12)), ("K16", 16, clique(16)),
        ("K13-pairs", 13, clique(13)-{(i, i+1) for i in range(0, 12, 2)}),
        ("K15-cycle", 15, clique(15)-power(15, 1)),
        ("C11^3", 11, power(11, 3)), ("C13^3", 13, power(13, 3)),
        ("C15^3", 15, power(15, 3)), ("C21^5", 21, power(21, 5)),
        ("union", 22, union(8, clique(8), bipartite(7, 7))),
        ("hybrid", 22, union(8, clique(8)-{(0,1)}, bipartite(7, 7)-{(0,7)})
                                 | {(0, 8), (1, 15)}),
        ("sparse-bridge", 17, union(8, clique(8)-{(1,2)}, power(9, 2))
                              | {(1, 8), (2, 10)}),
        ("two-K9", 18, union(9, clique(9)-{(0,1),(3,4)}, clique(9)-{(2,7),(4,6)})
                       | {(0,11),(1,16),(3,13),(4,15)}),
    ]
    def run_case(n, original, detailed):
        if not original:
            check_total(n, original, [0]*n, {}, 4)
            return
        m, edges, d = regularize(n, original)
        adj = adjacency(m, edges)
        colors = vizing(m, edges, d, rnd, stats)
        g, inv = involutions(adj, colors, d)
        if detailed:
            process_test(adj, g, inv, rnd, stats)
        labels, stages = two_injections(adj, g, rnd, stats)
        new = repair(adj, edges, colors, labels, stages, g, stats)
        check_total(m, edges, labels, new, d+4)
        check_total(n, original, labels[:n], {e: new[e] for e in original}, d+4)
        stats['vertices'] += m
        stats['edges'] += len(edges)
        stats['regularizations'] += int(m > n)
    for name, n, edges in named:
        try:
            run_case(n, edges, bool(edges) and name not in ("K13-pairs", "sparse-bridge"))
        except AssertionError as err:
            raise AssertionError(name) from err
    print("10  Extremal, cycle-power, disconnected and hybrid tests       PASS", len(named))
    count = 0
    for degree in (3, 5, 6, 7, 8, 9, 11, 14):
        for i in range(8):
            n = 2*(degree+2+i)
            run_case(n, regular(n, degree, rnd), i == 0)
            count += 1
    for n in (6, 8, 9, 10, 12, 14):
        for k in (1, 2, 3, 4):
            keep = {e for e in sorted(clique(n)) if rnd.draw(6) < k}
            run_case(n, keep, False)
            count += 1
    print("11  Random regular/irregular graphs and restrictions           PASS", count)
    assert min(stats[k] for k in ('degree3', 'odd', 'even', 'second', 'loops',
                                  'prefix', 'whole', 'shared', 'cells', 'batches')) > 0
    print("    " + " ".join(k+"="+str(stats[k]) for k in sorted(stats)))


def barrier_tests():
    # For every D from 2 through the largest integer below the bound,
    # (9) would put zero senders in every main batch on K_{D,D}.
    stop = (1/((1+4*xi)*h)).__ceil__() - 1
    assert stop >= 2 and (1+4*xi)*h*stop < 1 <= (1+4*xi)*h*(stop+1)
    assert Q(1, 4) > eps and 3*f < 1
    # Zero-based version of the star in Section 11.
    edges = clique(4)
    colors = {(0, 1): 0, (2, 3): 0, (0, 2): 1, (1, 3): 1, (0, 3): 2, (1, 2): 2}
    labels = [2, 0, 1, 3]
    adj = adjacency(4, edges)
    g, _ = involutions(adj, colors, 3)
    assert [g[x][c] for x, c in enumerate(labels)] == [3, 0, 0, 3]
    assert len({colors[0, x] for x in (1, 2, 3)}) == 3
    assert all(colors[0, x] in (labels[0], labels[x]) for x in (1, 2, 3))
    total = repair(adj, edges, colors, labels, [0, 0, 1, 1], g, Counter())
    check_total(4, edges, labels, total, 7)
    assert len({total[0, x] for x in (1, 2, 3)}) == 3
    for m in range(3, 26):
        n = 2*m
        period = n-1
        half = pow(2, -1, period)
        colors = {(x, y): (x if y == period else ((x+y)*half) % period) for x,y in clique(n)}
        for x in range(n):
            assert {colors[edge(x,y)] for y in range(n) if x != y} == set(range(period))
        assert n-2 > m
    print("12  Timetable integrality and three-fresh-color obstruction    PASS")


def main():
    probability_checks()
    graph_parameter_checks()
    injection_checks()
    contact_checks()
    repeat_checks()
    final_checks()
    forcing_tests()
    ticket_tests()
    rnd, stats = Generator(16420261212), Counter()
    row_tests(rnd, stats)
    graph_suite(rnd, stats)
    barrier_tests()


# Part II certificates. Sparse Laurent polynomials in l = ceil(log2 D).
# There is no construction of a 2^(10^12)-vertex graph or even that integer.
class Laurent:
    lo = 10**12
    def __init__(self, value=0, exp=0):
        if isinstance(value, Laurent):
            self.terms = dict(value.terms)
        elif isinstance(value, dict):
            self.terms = {i: Q(v) for i, v in value.items() if v}
        else:
            assert isinstance(value, (int, Q))
            self.terms = {exp: Q(value)} if value else {}
    def __add__(self, other):
        tmp = dict(self.terms)
        for i, v in Laurent(other).terms.items():
            tmp[i] = tmp.get(i, 0) + v
        return Laurent(tmp)
    __radd__ = __add__
    def __neg__(self):
        return Laurent({k: -v for k, v in self.terms.items()})
    def __sub__(self, other):
        return self + (-Laurent(other))
    def __rsub__(self, other):
        return Laurent(other) + (-self)
    def __mul__(self, other):
        out = {}
        right = Laurent(other).terms
        for i, v in self.terms.items():
            for j, w in right.items():
                out[i+j] = out.get(i+j, 0) + v*w
        return Laurent(out)
    __rmul__ = __mul__
    def __pow__(self, k):
        assert isinstance(k, int)
        if len(self.terms) == 1:
            (e0, v0), = self.terms.items()
            return Laurent(v0**k, e0*k)
        assert k >= 0
        ans = Laurent(1)
        for _ in range(k):
            ans = ans*self
        return ans
    def __truediv__(self, den):
        den = Laurent(den)
        assert len(den.terms) == 1 and next(iter(den.terms.values())) > 0
        return self*den**(-1)
    def __rtruediv__(self, other):
        return Laurent(other)/self
    def pos(self):
        # Divide by l^highest and drop all positive lower terms.
        # For a negative coefficient, replace l^(-gap) by its upper bound
        # lo^(-min(gap,20)). Thus a positive return is a rigorous certificate.
        if not self.terms:
            return False
        high = max(self.terms)
        lower = self.terms[high] + sum(v/self.lo**min(high-i, 20)
                                        for i, v in self.terms.items() if i < high and v < 0)
        if lower <= 0:
            raise AssertionError(("not certified positive", self.terms))
        return True
    def __gt__(self, other):
        return (self-other).pos()
    def __lt__(self, other):
        return (Laurent(other)-self).pos()
    def __eq__(self, other):
        return self.terms == Laurent(other).terms


def part_two_numbers():
    l = Laurent(1, 1)
    T = l**1000
    z = T**(-120000)  # upper bound on D^{-1}
    tau, r, a, E, eps, P, delta, f, eta, xi, b, h = (
        T**(-k) for k in (6, 18, 40, 150, 180, 200, 590, 700, 900, 4000, 12500, 16000)
    )
    F, lam, M = T**50000, 2*T**35, T**20000
    L, K = 100000, T
    Ep = T**(-100)
    C = T**(-90000)
    p0, d0 = f/2, 4*h/f
    alpha, rho = l**(-10), l**(-10)/4
    B0 = (1-alpha)*(1+alpha-rho)
    theta, g0 = T**(-65), T**(-14)
    # Threshold, cost exponent and all monotone logarithms.
    assert 2**40 > Laurent.lo
    assert Laurent.lo-1 > 120000000*40
    assert C > 401*l*z and 1400*1000*l < T
    assert 1+eta < 2 and f-eta > p0 and d0 < Q(1, 10)
    assert (1+alpha-rho)*(1-alpha/2) > 1+eta
    assert 1 < 1+alpha-rho and B0 > Q(1, 2) and B0 < 1
    assert rho > T**(-1) and rho > l**(-20)
    # LLL constants, including half and 1/1000 tolerances.
    u, B = T**(-5600), T**1500
    assert 16*u*B < xi/10000 and 10*b*B < u*xi/10000
    assert u*xi*h*h/10000 > 2*C
    assert xi*xi*h/64 > 2*C and h*h/(200*F) > C
    assert b > 2*z and T**(-8) < t(-6)
    assert xi**4/(10**6*l**30) > 402*l*z
    assert T/(10**6*l**20) > 402*l and l**3/10 > 402*l
    assert (100*l**10)**3 == 10**6*l**30
    assert 100000*2**36*z < 1 and 36+15+1 < 80 and 18+3+1 < 40
    assert 6+1 < 15 and 2+30+2 < 80
    # Group thresholds and (24).
    small, cut = T**(-160), T**(-100)
    assert (cut-z)*(r-cut) > 2*eps and cut*(1-r-cut) > 2*eps
    assert 2*eps/(r/2) < small and r-cut > r/2
    assert 2*eps+small < E and 4*eps+small < r
    assert 2*(1-r-small)-1 > Q(9, 10)
    assert 1+small-(1-r) < 2*r
    assert E/a**2 < tau/2 and (1-tau/2)*(1+small)+r+E/a**2 < 1
    # (1+1/l)^(l+1) <= e*(1+1/l); the additive prefix error even
    # without contraction is bounded by (l+1)l^4/10.
    assert 3*(1+1/l) < 4 and (l+1)*l**4/10 < l**5
    assert 10*(2+z)+l**5 < 2*l**5
    assert 20*E+2*a*l**5+20*E**2/a**2+2*(E/a**2)*l**5 < T**(-38)
    assert 4*alpha*l**5 < Q(1, 2) and alpha+xi**2 < Q(1, 2)
    assert 3*l**5*z < xi**2
    # Geometry of danger and forced pairs.
    assert (1+3*g0)*(1-g0-E/a) > 1
    assert 1+3*g0 < 2 and 3+6*l**5 < 10*l**5 and 10*l**5*alpha < Q(1, 4)
    assert 2*alpha < Q(1, 4) and Q(2, 16*50*9) > Q(1, 10**6)
    assert 3*g0*T+z < Q(1, 2)
    assert 1/(16*r) > T**13 and 1/(32*r) > T**12
    assert small+2*E < 3*E and tau/4-T**(-12) > C
    print("13  Logarithmic parameter domain, mixing and sink selections  PASS")
    # Row denominator comparisons and ticket mass. Test the coefficient of m_x.
    assert 6+2*(1+alpha-rho) < 9
    assert alpha*(1+alpha-rho)*E/a**2 < (B0-10*xi**2)*theta
    assert alpha*(1+alpha-rho)*2*r < (B0-10*xi**2)*T**(-16)
    assert (1+alpha-rho)*(3*small+3*xi**2+2*z)+6*xi**2 < 10*r
    assert 1-tau < (1-tau/2)*(1-T**(-16))
    assert 10*xi**2 > 3*xi**2+z and small+10*xi**2+2*l**5*z < T**(-140)
    assert (1-4*alpha)*(1-rho)**2*rho-xi**2 > rho/2
    # Matrix moment at k=1000*l; (8/100)^k <= 2^{-3k}, D <= 2^l.
    assert Q(8, 100) < Q(1, 8) and 3000*l > 401*l+2
    assert (20000*l)**2*z < xi**4
    # Timetable, (29), and nonneighbor counts.
    assert (1-tau)*((1-alpha)*(1-small)-xi**2-6*E)-3*xi > 1-2*alpha
    assert (tau+f)*(1+z)+tau+3*xi < 3*tau
    assert tau*((1-alpha)*(1-small)-xi**2)-3*xi-3*E > Q(9, 10)*tau
    assert (tau+f)*(1+small+z)+6*E+3*xi < Q(101, 100)*tau
    assert tau*xi**2+3*xi < 4*xi
    assert f/delta+T**7*theta+xi/delta < T**(-57)
    for lower, factor in ((Laurent(1), Q(8, 10)), (r, Q(7, 10)), (g0, Q(7, 10))):
        assert tau*(rho*((1-alpha)*(lower-small)-xi**2)-xi**2)-3*xi > factor*lower*rho*tau
    # Main rates. Divide by the ideal rate, use p,v>=f/2 and B0>1/2.
    assert 10*xi**2+4*xi < 20*xi
    assert 10*xi**2+8*xi < 20*xi
    assert B0*p0**2-20*xi > Q(2, 5)*p0**2
    assert 500*xi/f**2 < eta
    assert (1+eta)*(1-40*xi/p0**2) > 1+40*xi+2*xi/p0
    assert 10*d0*z/p0**2 < xi*h/1000
    assert 20*d0 < B*h and 100*xi/p0**2 < T**(-2000)
    assert 8*d0 < Q(1, 2) and 36*d0 < b/16
    print("14  Weighted reserve, matrix moment, timetable and hazards    PASS")
    # Tilted contacts and powers. I=17000 ceil(log2 T), so 2^I<=T^17000*2^17000.
    assert 2**17 < T and 17*1000 == 17000
    assert 18000+40 < 20000 and 1000*l*17000+L+2 < T
    assert 6*M/F < xi and 12*M/F < xi
    assert 50000*1000*l/lam < T**(-30) and lam*a < 1
    assert 10*(2*(1+xi)+xi/p0) < 100 and 30 < 500
    assert 2*T**(-57) < T**(-56)
    # (3/K)^L < T^(-L/2); 2*3/K < 1/2 for the geometric tail.
    assert T > 9 and 6/T < Q(1, 2)
    assert 8*T**(-(L//2))/a < b/16 and 8*T**(-(L//2))/r < b/16
    assert K*(100*T*(2*E+20*a*xi/f)+T**(-56)*(2*E+2*a)) < T**(-93)
    assert 2*a*(L+1) < T**(-38) and (1/h+1)*a*2*T**(-17000)*T < T**(-100)
    assert T**(-30)+T**(-38)+T**(-93)+T**(-100) < T**(-29)
    assert 2*E+E/a+10*xi/p0 < Ep
    assert T**4*lam*Ep < Q(1, 10) and T**3 > 80
    assert 4*((f/delta+T**7*theta)*(2*E+E/a)+(xi/delta)*(1+2*a+2*E+E/a)) < T**(-130)
    assert 2*(100*Ep*T+xi+T**(-130)+T**(-90)) < T**(-80)
    assert xi*h > C and T**(-90) > C
    # (32), including accumulated weight, selection loss and killed cells.
    assert T**(-140)+2*T**(-38)+12*E+3*xi+tau < 3*tau
    assert 8*(2*d0+4*d0**2) < B*h and 40*d0**2 < xi*h
    assert B0-3*tau > (1-10*tau)*(B0+10*r+4*xi/p0**2)
    assert 12*xi/p0**2 < T**(-100) and 40/p0**2 < B
    assert (10*tau+f)*3*tau+2*T**(-100) < 100*tau**2
    # (33). All same-step path lengths, including the last residual set.
    assert 2*l**5*z < xi*h/4
    assert 20*z/p0**2 < xi*h*h/32
    assert 2*h*(4*d0)**2 < xi*h*h/200
    assert 160*d0*z/p0**2 < xi*h*h/200
    assert 2*(4*d0)**3 < xi*h*h/200
    assert Q(48, 200) < Q(1, 3) and xi*h*h/16 > C
    print("15  Veto transfer, residual columns and root re-entry         PASS")
    # Repeats and protected residual lists.
    assert 2*(Q(9, 10)*eps*(1-2*E/a**2)-(E/a**2)*(eps/10+z)) > eps
    assert (1-2*alpha)*eps-2*xi**2 > Q(8, 10)*eps
    assert (1-theta)*Q(8, 10)*eps-2*xi > Q(6, 10)*eps
    assert 1+eta < Q(3, 2) and 1+eta < 2*(1-3*P)
    assert 24*P+xi < 30*P and rho/2-62*P-xi-z > rho/3
    assert 2*(1+z) < Q(10, 3) and 10 < 20*(1-3*P)**2
    assert 2*(4+16*h) < 10 and 6*h/P < Q(1, 3) and 10*P*h > C
    assert (1-theta)/10 > Q(1, 20)
    assert P*(2*xi+40*h+xi+50*P+20*P+2*xi) < 500*P**2
    assert (rho*P*Q(6, 10)*eps/20-2*(500*P**2+xi+z))/3 > rho*P*eps/200
    assert rho*P*eps/400 > xi
    assert rho*eps*P**2/400 > 2*delta and 4*xi+5*T**(-2000) < delta
    assert (rho*((1-alpha)*tau-E/a**2)-T**(-7))*eps/10 > 2*delta
    assert 36*T**(-57)+24*T**(-57) < T**(-40)/16
    assert T**(-45)/2-12*T**(-57) > C
    # Exceptional assignments, pairs, occupied sets and exterior costs.
    assert E/a+2*T*E/tau < T**(-109)
    assert T**(-109)+2*T*T**(-80)/tau < T**(-72)
    loss = 2*T**(-29)+6*E+2*T**(-45)+T**70*E+xi*h/2
    assert Q(7, 10)*r*rho*tau-loss > T**(-25)
    assert 2*T**25*(T**(-109)+T**(-72)+T**(-70))+16*T**(-47) < T**(-35)/16
    assert T**(-40)/2-4*T**(-47) > C
    assert 4*r*(L+1)+4*K*T**25*E < T**(-16)
    assert Q(9, 10)*rho**2*tau-5*T**(-2000)-4*E-T**(-109)-4*r-2*(T**(-45)+T**(-40))-4*z > T**(-7)
    assert 2*T**7*(3*E+12*E+2*r)+96*T**7*E < T**(-8)/16
    assert T**(-40)/4-12*T**7*E > C
    print("16  Reserved repeats, marked columns and double rows          PASS")
    # Restricted permutations (37)-(39).
    im = 3*z/tau    # 1/m <= im
    J, w = l**100, l**(-1000)
    assert rho/20 > 2*l**(-20)
    assert rho/(4*l**2) > l**(-20)
    assert rho/2*(rho/(4*l**2))**2 - im > l**(-40)
    assert im < l**(-2) and 2*l**(-2) < Q(1, 2)
    assert 2/l < 5 and 20*w/rho < 1
    assert 2*w < Q(1, 2) and 2*J*l**(-2800) < w/2
    assert l**40*(1+2*(2*J)**3*l**(-2800)) < J
    assert Q(9, 10)*tau - T**(-109) - 3*E > tau/3
    assert rho*tau/6 > 5*T**(-2000)+4*E+T**(-109)+3*E
    assert Q(8, 10)*rho*tau-T**(-109)-6*E > Q(101, 200)*rho*tau
    assert r+T**(-45)+2*T**(-40)+z < 10*T**(-1)*tau/3
    assert 2*T**(-1)*tau+T**(-38)+2*T**(-16)+2*(T**(-45)+2*T**(-40))+xi*h/2 < 10*T**(-1)*tau/3
    assert 10*T**(-1) < rho/6 and 10*T**(-1)*l**20+9*xi**2*l**40/tau**2 < rho/2
    assert 600*J*tau < Q(1, 2) and 6*J*(r+100*tau**2)/tau+1200*J*tau < l**(-2800)
    print("17  Switching induction, all word lengths and final masks     PASS")


def prefix_mix(adj, colors, q, rnd, stats):
    """Two overlapping power-of-two palettes. Flip whole alternating paths."""
    m = 1 << (q.bit_length()-1)
    if m == 1:
        return
    n = len(adj)
    for start in dict.fromkeys((0, q-m)):
        for digit in range(m.bit_length()-2, -1, -1):
            g, inv = involutions(adj, colors, q-1)
            before = [inv[x][x] for x in range(n)]
            affected = {}
            changed_edges = {}
            for x in range(n):
                missing = before[x]
                if not start <= missing < start+m or x in affected:
                    continue
                other = start+((missing-start) ^ (1 << digit))
                at, color, path = x, other, []
                while g[at][color] != at:
                    nxt = g[at][color]
                    path.append(edge(at, nxt))
                    at, color = nxt, missing if color == other else other
                assert len(set(path)) == len(path) and at != x and at not in affected
                assert before[at] == color
                flip = rnd.draw(2)
                for end in (at, x):
                    affected[end] = before[end] if not flip else missing+other-before[end]
                if flip:
                    for e in path:
                        assert e not in changed_edges
                        changed_edges[e] = missing+other-colors[e]
                stats['components'] += 1
                stats['flipped'] += flip
                stats['max_path'] = max(stats['max_path'], len(path))
            colors.update(changed_edges)
            _, after = involutions(adj, colors, q-1)
            for x in range(n):
                assert after[x][x] == affected.get(x, before[x])
                if x in affected:
                    assert (before[x]-start) >> (digit+1) == (after[x][x]-start) >> (digit+1)
            stats['rounds'] += 1


def path_search(adj, g, inv, rnd, stats):
    """Exact finite search for a repair by paths, with no cycle permitted."""
    n = len(adj)
    mu = [inv[x][x] for x in range(n)]
    order = list(range(n))
    rnd.shuffle(order)
    rank = {x:i for i, x in enumerate(order)}
    W = set()
    for x in order:
        if all(mu[y] != mu[x] for y in adj[x] & W):
            W.add(x)
    assert all(mu[x] != mu[y] for x in W for y in adj[x] & W)
    color = [mu[x] if x in W else -1 for x in range(n)]
    out = [-1]*n
    incoming = [0]*n
    rest = set(range(n))-W
    def cyclic(x, y):
        while y >= 0:
            if x == y:
                return True
            y = out[y]
        return False
    def solve():
        if not rest:
            return True
        best, options, sender = None, None, None
        for x in rest:
            blocked = {color[z] for z in adj[x]}
            choices = [y for y in sorted(adj[x]) if inv[x][y] not in blocked and
                       incoming[y] < 1+int(y in W) and not cyclic(x, y)]
            if not choices:
                return False
            score = (len(choices), rank[x])
            if best is None or score < best:
                best, options, sender = score, choices, x
        rest.remove(sender)
        rnd.shuffle(options)
        options.sort(key=lambda y:(y not in W, incoming[y]))
        for y in options:
            incoming[y] += 1
            color[sender] = inv[sender][y]
            out[sender] = y
            if solve():
                return True
            incoming[y] -= 1
            color[sender] = out[sender] = -1
            stats['path_backtracks'] += 1
        rest.add(sender)
        return False
    if not solve():
        return None
    assert all(all(color[y] != color[x] for y in adj[x]) for x in range(n))
    assert all(incoming[x] <= 1+int(x in W) for x in range(n))
    assert all(g[x][c] == (x if x in W else out[x]) for x, c in enumerate(color))
    # Split the certificate into main and reserved sends, then replay ordered
    # batches. Main may touch a reserve target only via its extra ticket.
    R = {x for x in range(n) if rnd.draw(3) == 0}
    main, last = [], []
    reserve_used, bonus_used, ordinary_used = set(), set(), set()
    for x in order:
        y = out[x]
        if y == -1:
            continue
        if y in R and y not in reserve_used:
            last.append(x)
            reserve_used.add(y)
        elif y not in R and y not in ordinary_used:
            main.append(x)
            ordinary_used.add(y)
        else:
            assert y in W and y not in bonus_used
            main.append(x)
            bonus_used.add(y)
    assert not (ordinary_used & R) and reserve_used <= R and bonus_used <= W
    assert len(set(last)) == len(last) and len(main)+len(last)+len(W) == n
    assigned = set(W)
    reverse = {}
    def root(x):
        seen = set()
        while x in reverse:
            assert x not in seen and x not in W
            seen.add(x)
            x = reverse[x]
        return x
    for part in (main, last):
        for start in range(0, len(part), 3):
            block = part[start:start+3]
            pending = set(range(n))-assigned
            roots = {root(x): x for x in pending}
            assert len(roots) == len(pending)
            contracted = {x: roots[out[x]] for x in block if out[x] in roots}
            for x in block:
                curr = x
                seen = set()
                while curr in contracted:
                    assert curr not in seen
                    seen.add(curr)
                    curr = contracted[curr]
                y = out[x]
                if y not in W:
                    assert y not in reverse
                    reverse[y] = x
            assigned.update(block)
    assert len(assigned) == n
    stats['sinks'] += len(W)
    stats['ordinary'] += len(ordinary_used)
    stats['extra'] += len(bonus_used)
    stats['reserved'] += len(reserve_used)
    stats['double_sinks'] += sum(incoming[x] == 2 for x in W)
    return color, out


def path_repair(adj, colors, labels, out, stats):
    q = len(adj[0])+1
    rejected = {edge(x, y) for x, y in enumerate(out) if y >= 0}
    assert rejected == {e for e, c in colors.items() if c in {labels[e[0]], labels[e[1]]}}
    forest = adjacency(len(adj), rejected)
    assert max(map(len, forest)) <= 2
    new = {e:c for e, c in colors.items() if e not in rejected}
    for x in range(len(adj)):
        if len(forest[x]) != 1:
            continue
        pos, count = x, 0
        while forest[pos]:
            assert len(forest[pos]) == 1
            y = forest[pos].pop()
            forest[y].remove(pos)
            new[edge(pos, y)] = q+count % 2
            count += 1
            pos = y
        stats['repair_length'] = max(stats['repair_length'], count)
    assert all(not row for row in forest)
    check_total(len(adj), set(colors), labels, new, q+2)
    return new


def path_graphs():
    rnd, stats = Generator(16431003), Counter()
    cases = [(j, clique(j)) for j in (5, 6, 7, 8, 9, 10, 11, 12, 16, 25, 30)]
    cases += [(2*j, bipartite(j, j)) for j in (4, 6, 7, 8, 10, 20)]
    cases += [(j, power(j, 3)) for j in (11, 13, 15, 17, 25)]
    cases += [(13, clique(13)-{(i,i+1) for i in range(0, 12, 2)}),
              (15, clique(15)-power(15, 1)),
              (22, union(8, clique(8)-{(0,1)}, bipartite(7, 7)-{(0,7)}) | {(0,8),(1,15)}),
              (22, union(8, clique(8), bipartite(7, 7))),
              (17, union(8, clique(8)-{(1,2)}, power(9, 2)) | {(1,8),(2,10)})]
    for d in (4, 6, 7, 8, 10, 15, 20, 32):
        for i in range(5):
            n = 2*(d+i+2)
            cases.append((n, regular(n, d, rnd)))
    for n in (6, 8, 9, 10, 12, 15):
        for density in (2, 4):
            cases.append((n, {e for e in sorted(clique(n)) if rnd.draw(6) < density}))
    for n, original in cases:
        m, es, degree = regularize(n, original)
        adj = adjacency(m, es)
        for attempt in range(20):
            colors = vizing(m, es, degree, rnd, stats)
            prefix_mix(adj, colors, degree+1, rnd, stats)
            g, inv = involutions(adj, colors, degree)
            result = path_search(adj, g, inv, rnd, stats)
            if result is not None:
                break
        assert result is not None, (n, degree, len(original))
        stats['retries'] += attempt
        new = path_repair(adj, colors, *result, stats)
        check_total(n, original, result[0][:n], {e:new[e] for e in original}, degree+3)
        stats['vertices'] += m
        stats['edges'] += len(es)
    assert min(stats[k] for k in ('extra', 'double_sinks', 'ordinary', 'reserved', 'flipped')) > 0
    print("18  Alternating paths, roots, two-ticket replay and D+3 tests PASS", len(cases))
    print("    " + " ".join(k+"="+str(stats[k]) for k in
          ('vertices','edges','components','flipped','max_path','sinks','double_sinks',
           'ordinary','extra','reserved','repair_length','retries')))


def sink_probability_spaces():
    # Missing-color selection, including same-color edges and distinct-color
    # independence. Enumerate rather than sample even the Bernoulli thinnings.
    alpha0 = Q(1, 16)
    for n, edges, colors in (
        (4, clique(4), {(0,1):0, (2,3):0, (0,2):1, (1,3):1, (0,3):2, (1,2):2}),
        (5, clique(5), {(x,y):(x+y) % 5 for x,y in clique(5)}),
        (4, power(4, 1), {(0,1):0,(1,2):1,(2,3):0,(0,3):2}),
    ):
        adj = adjacency(n, edges)
        q = len(adj[0])+1
        g, inv = involutions(adj, colors, q-1)
        mu = [inv[x][x] for x in range(n)]
        jnb = [{y for y in adj[x] if mu[y] == mu[x]} for x in range(n)]
        lamps = [Q(1, 2)/(1-2*alpha0)**len(row) for row in jnb]
        assert all(0 <= prob <= 1 for prob in lamps)
        laws = Counter()
        for marks in it.product((0, 1), repeat=n):
            p = prod(2*alpha0 if bit else 1-2*alpha0 for bit in marks)
            survivors = [x for x in range(n) if marks[x] and not any(marks[y] for y in jnb[x])]
            for kept in it.product((0, 1), repeat=len(survivors)):
                w = frozenset(x for x, bit in zip(survivors, kept) if bit)
                m = prod(lamps[x] if bit else 1-lamps[x] for x, bit in zip(survivors, kept))
                laws[w] += m*p
        assert sum(laws.values()) == 1
        for z in range(n):
            assert sum(p for ws,p in laws.items() if z in ws) == alpha0
            for c,y in enumerate(g[z]):
                lift = 1-alpha0 if mu[z] == mu[y] else Q(1)
                mean = sum(p*(z not in ws)*(1+lift*(y in ws)) for ws,p in laws.items())
                ideal = (1-alpha0)*(1+alpha0) if z != y else 1-alpha0
                assert mean == ideal
                if z != y:
                    avail = [(ws, p) for ws,p in laws.items()
                             if all(mu[x] != c for x in adj[z] & ws)]
                    assert sum(p for ws,p in avail if y in ws) == alpha0*sum(p for ws,p in avail)
        # Exact rather than asymptotic check of every product expectation in (27).
        rho0 = Q(1, 3)
        for z in range(n):
            for X in it.chain(it.combinations([u for u in range(n) if u != z], 1),
                              it.combinations([u for u in range(n) if u != z], 2)):
                totals = [Q(0)]*q
                for mask in it.product((0, 1), repeat=n):
                    mass = prod(rho0 if bit else 1-rho0 for bit in mask)
                    for c in range(q):
                        if all(mask[g[x][c]] for x in X) and not mask[g[z][c]]:
                            totals[c] += mass
                assert all(v == rho0**len(X)*(1-rho0) for v in totals)
    print("19  Sink selection and first/extra ticket probabilities       PASS")


def rotation_tests():
    # Every square mask of orders 3 and 4, every compatible perfect matching,
    # every ordered three-row rotation. Compute using bit masks of allowed cells.
    tests, switches, broken = 0, 0, 0
    for m in (3, 4):
        perms = list(it.permutations(range(m)))
        def bits(p):
            return sum(1 << (i*m+j) for i,j in enumerate(p))
        codes = [bits(p) for p in perms]
        transitions = []
        for p in perms:
            possibilities = []
            for x, a0, b0 in it.permutations(range(m), 3):
                u0 = list(p)
                u0[x], u0[a0], u0[b0] = p[a0], p[b0], p[x]
                j = perms.index(tuple(u0))
                middle = (a0, u0[a0])
                # All newly created cells disjoint from the initial row and
                # column are precisely the middle cell in the proof of (39).
                assert [(i, u0[i]) for i in range(m)
                        if i != x and u0[i] != p[x] and u0[i] != p[i]] == [middle]
                assert u0.index(p[x]) == b0
                old = list(u0)
                old[x], old[a0], old[b0] = u0[b0], u0[x], u0[a0]
                assert tuple(old) == p
                possibilities.append((j, x, p[x]))
            transitions.append(possibilities)
        for mask in range(1 << (m*m)):
            valid = {j for j, code in enumerate(codes) if mask & code == code}
            if not valid:
                continue
            tests += 1
            reverse = Counter()
            for i in valid:
                for j, x, c in transitions[i]:
                    if j in valid:
                        reverse[j, x, c] += 1
                        switches += 1
                    else:
                        broken += 1
            assert max(reverse.values(), default=0) <= m
    assert switches and broken
    print("20  Exhaustive square masks and three-row reverse counts      PASS", tests, switches)


def restricted_tests():
    # Build Latin involutions, enumerate reserve masks, and check walk labels
    # and actual perfect matchings via the allowed cells, for small odd cliques.
    cases, found = 0, 0
    for n in (3, 5, 7):
        colors = {(x,y):(x+y) % n for x, y in clique(n)}
        g, _ = involutions(adjacency(n, clique(n)), colors, n-1)
        for x in range(n):
            assert sorted(g[x]) == list(range(n))
            assert sorted(g[t][x] for t in range(n)) == list(range(n))
        # Fixed row/column masks, all choices for which targets are reserved.
        for flags in it.product((0, 1), repeat=n):
            chosen = [x for x, active in enumerate(flags) if active]
            if not chosen:
                continue
            cols = list(range(len(chosen)))
            possible = {x:[c for c in cols if flags[g[x][c]]] for x in chosen}
            for p in it.permutations(cols):
                if all(c in possible[x] for x,c in zip(chosen,p)):
                    assert len(set(p)) == len(chosen)
                    assert all(g[x][c] in chosen for x,c in zip(chosen,p))
                    found += 1
                    break
            cases += 1
        # The centered signs are +/-1 after multiplying by two. Compute trace
        # of the fourth power two ways, by target repetitions and mask average.
        even = 0
        for x,y,c,d_ in it.product(range(n), repeat=4):
            mult = Counter([g[x][c],g[y][c],g[y][d_],g[x][d_]])
            even += int(all(v % 2 == 0 for v in mult.values()))
        trace = 0
        for signs in it.product((-1, 1), repeat=n):
            for x,y in it.product(range(n),repeat=2):
                trace += sum(signs[g[x][c]]*signs[g[y][c]] for c in range(n))**2
        assert trace == even*2**n
    print("21  Reserve submatrices and exact fourth-moment enumeration    PASS", cases, found)

def fixed_base_tests():
    # The two disjoint cells in the six-cycle example of Section 22.
    allowed = {(i, i) for i in range(3)} | {(i, (i+1) % 3) for i in range(3)}
    matchings = [p for p in it.permutations(range(3))
                 if all((i, j) in allowed for i, j in enumerate(p))]
    keep = [p for p in matchings if p[1] != 2]
    assert len(matchings) == 2 and len(keep) == 1
    assert Q(sum(p[0] == 0 for p in matchings), len(matchings)) == Q(1, 2)
    assert Q(sum(p[0] == 0 for p in keep), len(keep)) == 1

    # For every proper q-vertex coloring of K4 and K8, form all real
    # conflict edges. Directly test the path obstruction without using XOR
    # summation as the acyclicity test.
    counted = Counter()
    for j in (2, 3):
        n = 1 << j
        vertices = set(range(n))
        edges = clique(n)
        colors = {e: e[0] ^ e[1] for e in edges}
        g, _ = involutions(adjacency(n, edges), colors, n-1)
        for x in range(n):
            assert g[x] == [x ^ c for c in range(n)]
        for label in it.permutations(range(n)):
            hits = {edge(x, g[x][c]) for x, c in enumerate(label) if c}
            assert len(hits) == n-1 and {colors[e] for e in hits} == vertices-{0}
            adj = adjacency(n, hits)
            if max(map(len, adj)) > 2:
                counted['high'] += 1
            else:
                reached = {0}
                todo = [0]
                while todo:
                    for y in adj[todo.pop()]:
                        if y not in reached:
                            reached.add(y)
                            todo.append(y)
                assert reached != vertices
                counted['disconnected'] += 1
        for bit in range(j):
            assert sum((c >> bit) & 1 for c in vertices-{0}) == n//2
        assert (n//2) % 2 == 0
    assert min(counted['high'], counted['disconnected']) > 0
    assert sum(counted.values()) == factorial(4) + factorial(8)
    print("22  Disjoint cells and all fixed-base K4/K8 permutations     PASS", sum(counted.values()))


class Components:
    """Disjoint sets. No graph library or numerical approximation."""
    def __init__(self, elems):
        self.parent = {x:x for x in elems}
    def find(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x
    def join(self, x, y):
        i, j = self.find(x), self.find(y)
        if i == j:
            return False
        self.parent[max(i,j)] = min(i,j)
        return True


def simultaneous_choices(rows, mate, stats):
    """Two distinct candidate donors per full head. A donor occurs once in
    the entire array. A matching pair, regarded as a resource, may occur twice."""
    X = set(rows)
    assert all(len(vs) == 2 for vs in rows.values())
    assert len({y for vs in rows.values() for y in vs}) == 2*len(X)
    assert all(mate[mate[i]] == i for i in mate)
    partner = lambda y: mate.get(y, y)
    comp = Components(X)
    cut = {}
    predecessor = {}
    for x in sorted(X):
        for y in rows[x]:
            z = partner(y)
            if z not in X:
                continue
            assert z != x and z not in predecessor
            predecessor[z] = x
            if not comp.join(x, z):
                cut[x] = y
    assert len({comp.find(x) for x in cut}) == len(cut)
    stats['cuts'] += len(cut)
    # Bipartite incidence multigraph. Edge IDs are actual donor vertices.
    # Row (0,x), resource (1,min(y,mate(y))). Preserve both parallel edges.
    inc = {}
    ends = {}
    for x in sorted(X):
        for y in rows[x]:
            if y == cut.get(x):
                continue
            r = (0,x)
            e = (1,min(y,partner(y)))
            ends[y] = r, e
            for node in (r,e):
                inc.setdefault(node, []).append(y)
    assert all(1 <= len(vals) <= 2 for vals in inc.values())
    assert all(len(inc[0,x]) == 2-int(x in cut) for x in X)
    # Walk each path from an end, then the remaining cycles.
    selected = {}
    shared = []
    used = set()
    for start in sorted(inc, key=lambda a: (len(inc[a]), a)):
        if all(y in used for y in inc[start]):
            continue
        nodes, labels = [start], []
        while True:
            last = nodes[-1]
            nexts = [y for y in inc[last] if y not in used]
            if not nexts:
                break
            y = nexts[0]
            used.add(y)
            labels.append(y)
            x, z = ends[y]
            nodes.append(z if x == last else x)
        if nodes[0] == nodes[-1]:
            assert len(labels) >= 2
            stats['parallel'] += int(len(labels) == 2)
            stats['rings'] += 1
            for i, node in enumerate(nodes[:-1]):
                if node[0] == 0:
                    selected[node[1]] = labels[i]
        elif nodes[0][0] == nodes[-1][0] == 0:
            xs = [node[1] for node in nodes[::2]]
            assert xs[0] in cut and xs[-1] in cut
            shared.append((xs, labels))
        else:
            if nodes[0][0] == 0:
                nodes.reverse()
                labels.reverse()
            assert nodes[0][0] == 1
            for i, node in enumerate(nodes):
                if node[0] == 0:
                    selected[node[1]] = labels[i-1]
    assert used == ends.keys()
    # Replace disjoint endpoint links one by one while preserving a forest.
    links = [(comp.find(xs[0]), comp.find(xs[-1])) for xs, labels in shared]
    assert len({x for pair in links for x in pair}) == 2*len(links)
    for i, (xs, labels) in enumerate(shared):
        trial = Components(X)
        for j, (u, v) in enumerate(links):
            if i != j:
                assert trial.join(u, v)
        a, b = links[i]
        assert trial.find(a) != trial.find(b)
        for h0 in range(len(xs)-1):
            u, v = comp.find(xs[h0]), comp.find(xs[h0+1])
            if trial.join(u, v):
                links[i] = u, v
                break
        else:
            raise AssertionError("an endpoint link cannot be trapped")
        stats['skipped_links'] += h0
        stats['max_skips'] = max(stats['max_skips'], h0)
        for j, x in enumerate(xs):
            selected[x] = labels[2*j if j <= h0 else 2*j-1]
        assert mate[selected[xs[h0]]] == selected[xs[h0+1]]
    assert set(selected) == X
    assert all(y in rows[x] and y != cut.get(x) for x,y in selected.items())
    owners = {y:x for x,y in selected.items()}
    assert len(owners) == len(X)
    check = Components(X)
    doubles = 0
    for y, x in owners.items():
        z = partner(y)
        if z in owners and z > y:
            assert check.join(comp.find(x), comp.find(owners[z]))
            doubles += 1
    assert doubles == len(shared)
    stats['doubles'] += doubles
    stats['max_doubles'] = max(stats['max_doubles'], doubles)
    return selected


def activation(selected, mate, stats):
    """Solve the simultaneous equations in an independently checked DAG."""
    X = set(selected)
    owner = {y:x for x,y in selected.items()}
    dependencies = {}
    followers = {x:[] for x in X}
    for x in sorted(X):
        if x not in mate:
            needed = {owner[x]} if x in owner else set()
        elif mate[x] not in owner:
            needed = set()
        else:
            needed = {owner[mate[x]]}
            if x in owner:
                needed.add(owner[x])
                stats['cross'] += 1
        dependencies[x] = needed
        for parent in needed:
            followers[parent].append(x)
    queue = deque(x for x in sorted(X) if not dependencies[x])
    values = {}
    while queue:
        x = queue.popleft()
        if x in mate and mate[x] not in owner:
            values[x] = False
        else:
            wanted = (x not in mate or values[owner[mate[x]]])
            donating = x in owner and values[owner[x]]
            values[x] = wanted and not donating
        for v in followers[x]:
            dependencies[v].remove(x)
            if not dependencies[v]:
                queue.append(v)
    assert set(values) == X
    receivers = {x for x in X if values[x]}
    donors = {selected[x] for x in receivers}
    assert len(donors) == len(receivers) and donors.isdisjoint(receivers)
    for x in X:
        assert (x in receivers) == ((x not in mate or mate[x] in donors) and x not in donors)
    return receivers, donors


def simultaneous_phase(n, arrows, matching, previous, current, stats):
    """Theorem U with incoming capacity two, or three at retired vertices."""
    vertices = set(range(n))
    assert arrows.keys() <= previous and previous.isdisjoint(current)
    assert (previous | current) <= vertices
    assert all(0 <= u < v < n for u,v in matching)
    assert len({x for e in matching for x in e}) == 2*len(matching)
    old = dict(arrows)
    frozen = {edge(y,x) for y,x in old.items()} | matching
    assert len(frozen) == len(old)+len(matching)
    cap = {x: 2+int(x in previous and x not in old) for x in vertices}
    older = [[] for _ in range(n)]
    for y,x in sorted(old.items()):
        older[x].append(y)
    assert all(len(older[x]) <= cap[x] for x in vertices)
    fresh_arrows, mate = {}, {}
    for u,v in sorted(matching):
        if u in current or v in current:
            assert not (u in current and v in current)
            y,x = (u,v) if u in current else (v,u)
            fresh_arrows[y] = x
        else:
            mate[u],mate[v] = v,u
    added = set(fresh_arrows.values())
    assert len(added) == len(fresh_arrows) and added.isdisjoint(current | mate.keys())
    X = {x for x in vertices if len(older[x]) == cap[x] and (x in mate or x in added)}
    stats['phases'] += 1
    stats['new_blanks'] += len(added)
    stats['roots'] += len(X & added)
    stats['joint'] += int(len(X & added)>1)
    stats['retired_roots'] += sum(cap[x] == 3 for x in X & added)
    assert X.isdisjoint(current)
    rows = {x:older[x][:2] for x in sorted(X)}
    selected = simultaneous_choices(rows, mate, stats)
    recv, donors = activation(selected, mate, stats)
    assert all(x in recv or x in donors for x in X & added)
    assert donors <= previous
    placed = {edge(x,selected[x]) for x in recv}
    assert len(placed) == len(recv)
    for y in donors:
        assert arrows.pop(y) in recv
    arrows.update(fresh_arrows)
    transfers = {}
    stats['active'] += len(recv)
    stats['released_overload'] += len(donors & X & added)
    for u,v in sorted(matching):
        if u in current or v in current:
            continue
        if {u,v}.isdisjoint(recv | donors):
            placed.add((u,v))
            continue
        assert u in donors or v in donors
        y,x = (u,v) if u in donors else (v,u)
        assert y not in arrows
        if x in X:
            assert x in donors or x in recv
        arrows[y] = x
        transfers[y] = x
        stats['paired'] += int(x in donors)
    stats['moves'] += len(transfers)
    for r0 in sorted(X & added):
        x, trace = r0, set()
        while x in recv:
            assert x not in trace
            trace.add(x)
            y = selected[x]
            if y not in transfers:
                break
            x = transfers[y]
        stats['longest_move'] = max(stats['longest_move'],len(trace))
    assert all(arrows[y] == x for y,x in fresh_arrows.items())
    assert arrows.keys() <= previous | current
    assert len({x for e in placed for x in e}) == 2*len(placed)
    assert all(x not in current for e in placed for x in e)
    assert len(placed) + len(arrows) == len(frozen)
    assert placed | {edge(y,x) for y,x in arrows.items()} == frozen
    assert len(transfers) <= len(recv) == len(donors)
    assert len(arrows) == len(old)+len(fresh_arrows)+len(transfers)-len(recv)
    assert arrows.keys() <= old.keys() | fresh_arrows.keys()
    incoming = Counter(arrows.values())
    for x in vertices:
        assert incoming[x] == (len(older[x])+int(x in added)
                               + int(x in transfers.values())-int(x in recv))
        assert incoming[x] <= 2+int(x in previous and x not in arrows)
        assert incoming[x]+int(x in arrows) <= 3
        stats['full'] += int(incoming[x]+int(x in arrows)==3)
    return placed


def universal_test(n, es, phi, psi, q, stats):
    assert set(psi) == es and len(phi) == n
    assert all(0 <= v < q+3 for v in phi) and all(0 <= c < q for c in psi.values())
    assert all(phi[x] != phi[y] for x, y in es)
    initial_conflicts = [(v,e) for e in es for v in e if phi[v] == psi[e]]
    conflict_vertices = {v for v,e in initial_conflicts}
    fixed_edges = {e for e in es if conflict_vertices.isdisjoint(e)}
    assert len(conflict_vertices) == len(initial_conflicts)
    assert len({e for v,e in initial_conflicts}) == len(initial_conflicts)
    unseen = set(es)
    initial = [set() for _ in range(q)]
    for e, c in psi.items():
        initial[c].add(e)
    completed = {}
    arrows = {}
    previous = set()
    for c, matching in enumerate(initial):
        current = {i for i in range(n) if phi[i] == c}
        retained = simultaneous_phase(n, arrows, matching, previous, current, stats)
        assert all(phi[u] != c and phi[v] != c for u, v in retained)
        assert retained.isdisjoint(completed)
        completed.update({e: c for e in retained})
        unseen -= matching
        previous |= current
        blanks = {edge(y, x) for y, x in arrows.items()}
        assert set(completed) | unseen | blanks == es
        assert len(completed) + len(unseen) + len(blanks) == len(es)
        assert arrows.keys() <= previous & conflict_vertices
    blankset = {edge(y, x) for y, x in arrows.items()}
    extra = 3
    assert all(phi[x] < q for x in arrows)
    colored = finish_blanks(n, es, completed, blankset, q, extra, stats, phi)
    check_total(n, es, phi, colored, q+extra)
    assert all(psi[e] == colored[e] for e in fixed_edges)
    assert {e for e in es if colored[e] >= q} == blankset
    assert len(blankset) == len(arrows) <= len(conflict_vertices)
    stats['fixed_edges'] += len(fixed_edges)
    stats['original_conflicts'] += len(initial_conflicts)
    stats['final_blanks'] += len(blankset)
    stats['graphs'] += 1
    stats['edges'] += len(es)
    stats['moved_clean'] += sum(psi[e] not in (phi[e[0]], phi[e[1]]) and psi[e] != colored[e]
                                for e in es)
    return colored


def total_color(n, edges, vertex_colors=None):
    """Construct and independently check a D+4 total coloring.

    The vertices are 0,...,n-1. Supply each undirected edge once, with
    either endpoint first. Optional prescribed vertex colors lie in 0,...,D+3.
    Returns a list of vertex colors and a dict keyed by increasing edges.
    """
    if not isinstance(n, int) or n < 0:
        raise ValueError("the vertex count must be a nonnegative integer")
    es = set()
    for x, y in edges:
        if not (isinstance(x,int) and isinstance(y,int) and 0 <= x < n and 0 <= y < n):
            raise ValueError("an endpoint is outside the vertex set")
        if x == y or edge(x,y) in es:
            raise ValueError("a loop or repeated edge is not allowed")
        es.add(edge(x,y))
    adj = adjacency(n,es)
    d = max(map(len,adj), default=0)
    if vertex_colors is None:
        phi = []
        for x in range(n):
            blocked = {phi[y] for y in adj[x] if y < x}
            phi.append(next(c for c in range(d+1) if c not in blocked))
    else:
        phi = list(vertex_colors)
        if (len(phi) != n or any(not isinstance(c,int) or not 0 <= c < d+4 for c in phi)
                or any(phi[x] == phi[y] for x,y in es)):
            raise ValueError("the vertex prescription must be proper and use the D+4 palette")
    stats = Counter()
    psi = vizing(n,es,d,Generator(164),stats)
    out = universal_test(n,es,phi,psi,d+1,stats)
    return phi,out


def total_color_interface():
    cases = 0
    for n in range(5):
        complete = sorted(clique(n))
        for mask in range(1 << len(complete)):
            es = {e for i,e in enumerate(complete) if mask >> i & 1}
            d = max(map(len,adjacency(n,es)),default=0)
            for preset in (None, list(range(d+4-n,d+4))):
                requested = None if preset is None else list(preset)
                phi,out = total_color(n,((y,x) for x,y in sorted(es)),preset)
                check_total(n,es,phi,out,d+4)
                if requested is not None:
                    assert phi == requested and preset == requested
                cases += 1
    assert cases == 2*sum(1 << comb(n,2) for n in range(5))
    for n,es,phi in ((-1, [], None), (1, [(0,0)], None),
                     (2, [(0,1),(1,0)], None), (2, [(0,2)], None),
                     (3, [(0,1)], [1,1,2]), (1, [], [4]), (1, [], [])):
        try:
            total_color(n,es,phi)
        except ValueError:
            continue
        raise AssertionError("invalid input was accepted")
    print("U6  Direct constructor on every graph through order four      PASS", cases)


def tree_pressure(depth, free_end):
    # Every old head has two incoming arrows. Its children are old donors.
    # In phase 2 they are matched to still more full heads. Every path from
    # the overloaded root has at least the indicated number of transfers.
    vertex, coloring = [3], {}
    live = [0]
    for layer in range(depth):
        new = []
        for x in live:
            for c in range(2):
                y = len(vertex)
                vertex.append(c)
                coloring[x, y] = c
                if layer+1 < depth or not free_end:
                    z = len(vertex)
                    vertex.append(3)
                    new.append(z)
                    coloring[y, z] = 2
        live = new
    coloring[0, len(vertex)] = 2
    vertex.append(2)
    return vertex, coloring


def phase_exhaustion():
    # Exhaust every directed partial map, matching and independent current
    # color class on up to five labeled vertices, with all phase roles.
    cases = 0
    stats = Counter()
    for n in range(6):
        vertices = set(range(n))
        def all_matchings(vs):
            if not vs:
                yield set()
                return
            x = min(vs)
            yield from all_matchings(vs-{x})
            for y in sorted(vs-{x}):
                for rest in all_matchings(vs-{x, y}):
                    yield rest | {(x, y)}
        matchings = list(all_matchings(vertices))
        for outputs in it.product(range(n), repeat=n):
            # A fixed point denotes no outgoing arrow.
            old = {x: z for x, z in enumerate(outputs) if x != z}
            old_edges = {edge(x, z) for x,z in old.items()}
            if len(old_edges) < len(old):
                continue
            load = Counter(old.values())
            if any(load[x] > 2+int(x not in old) for x in vertices):
                continue
            for mat in matchings:
                if mat & old_edges:
                    continue
                unassigned = sorted(vertices - old.keys())
                # All allowed roles, including retired vertices and later
                # vertices even when their status cannot affect any move.
                options = [(0,) if load[x] == 3 else (0, 1, 2) for x in unassigned]
                for assignment in it.product(*options):
                    current = {x for x, role in zip(unassigned, assignment) if role == 2}
                    if any(pair[0] in current and pair[1] in current for pair in mat):
                        continue
                    previous = set(old) | {x for x, role in zip(unassigned, assignment) if role == 0}
                    simultaneous_phase(n, dict(old), mat, previous, current, stats)
                    cases += 1
    assert cases > 0 and stats['active'] > 0
    print("U1  Exhaustive small directed phases, including empty graphs PASS", cases)


def universal_graphs():
    rnd, stats = Generator(164347913), Counter()
    named = [(0, set()), (1, set()), (9, set()), (2, {(0,1)})]
    named += [(n, clique(n)) for n in (4, 5, 6, 7, 8, 9, 12, 16, 25, 32, 63)]
    named += [(2*n, bipartite(n,n)) for n in (3, 5, 6, 7, 8, 12, 19, 40)]
    named += [(n, power(n, j)) for n, j in ((9,2),(11,3),(13,3),(15,3),(17,6),(40,11))]
    named += [(13, clique(13)-{(i,i+1) for i in range(0,12,2)}),
              (15, clique(15)-power(15,1)),
              (22, union(8, clique(8), bipartite(7,7))),
              (22, union(8, clique(8)-{(0,1)}, bipartite(7,7)-{(0,7)}) | {(0,8),(1,15)}),
              (17, union(8, clique(8)-{(1,2)}, power(9,2)) | {(1,8),(2,10)})]
    cases = list(named)
    for d in (3, 5, 6, 7, 8, 9, 15, 20, 32, 51):
        for j in range(5):
            n = 2*(d+2+j)
            cases.append((n, regular(n, d, rnd)))
    for n in (7, 8, 9, 10, 12, 13, 27, 38, 60):
        for j in (1, 3, 5):
            cases.append((n, {e for e in sorted(clique(n)) if rnd.draw(6) < j}))
    for n, es in cases:
        adj = adjacency(n, es)
        d = max(map(len, adj), default=0)
        q = d+1
        psi = vizing(n, es, d, rnd, stats)
        for trial in range(3):
            phi = [-1]*n
            if trial and d:
                # Adversarial old incidence pattern. Every neighbor of a
                # maximum-degree vertex initially hits that same vertex.
                x = min(i for i in range(n) if len(adj[i]) == d)
                for y in adj[x]:
                    phi[y] = psi[edge(x,y)]
                phi[x] = next(iter(set(range(q))-{phi[y] for y in adj[x]}))
            order = list(range(n))
            rnd.shuffle(order)
            for x in order:
                if phi[x] == -1:
                    avail = sorted(set(range(q))-{phi[y] for y in adj[x]})
                    phi[x] = avail[rnd.draw(len(avail))]
            perm = list(range(q))
            rnd.shuffle(perm)
            universal_test(n, es, [perm[a] for a in phi],
                           {e:perm[a] for e,a in psi.items()}, q, stats)
        # Extend an arbitrary proper vertex prescription using all q+3
        # labels. The second version forces hits at a protected maximum center.
        for force in (False, True):
            extended = [-1]*n
            if force and n:
                x = min(i for i in range(n) if len(adj[i]) == d)
                extended[x] = q + rnd.draw(3)
                for y in adj[x]:
                    extended[y] = psi[edge(x,y)]
            order = list(range(n))
            rnd.shuffle(order)
            for x in order:
                if extended[x] < 0:
                    choices = sorted(set(range(q+3))-{extended[y] for y in adj[x]})
                    extended[x] = choices[rnd.draw(len(choices))]
            universal_test(n, es, extended, psi, q, stats)
    for free in (False, True):
        for depth in (1, 2, 4, 6, 10, 12):
            phi, psi = tree_pressure(depth, free)
            test = Counter()
            assert max(map(len, adjacency(len(phi), psi))) + 1 == 4
            universal_test(len(phi), set(psi), phi, psi, 4, test)
            assert test['longest_move'] == depth and test['roots'] == 1
            assert test['active'] == depth and test['moves'] == depth-int(free)
            stats.update(test)
    # q may be smaller than D+1. Use 1-factorizations as direct input
    # to the theorem with every possible repair label appearing at vertices.
    for half in range(2, 17):
        n = 2*half
        q = n-1
        psi = {(x,y): (x if y == q else ((x+y)*pow(2,-1,q)) % q)
               for x,y in sorted(clique(n))}
        phi = list(range(n-3)) + [q,q+1,q+2]
        universal_test(n, set(psi), phi, psi, q, stats)
    # Force repeated orbits. Each copy of this gadget contains a directed
    # two-cycle of options. After one deletion, the last two rows depend
    # on the very same two-element orbit. Its two donors are also full heads.
    for count in (1, 2, 7):
        a, prev, cur, matching = {}, set(), set(), set()
        for j in range(2*count):
            x,u,c,d,w,f,g,h0 = range(8*j,8*j+8)
            a.update({x:u, c:x, d:x, w:u, g:w, h0:w})
            cur.add(f)
            prev.update((x,c,d,w,g,h0))
            matching.update({(x,f),(u,c)})
            if j%2:
                matching.add((w-8,w))
        st = Counter()
        simultaneous_phase(16*count,a,matching,prev,cur,st)
        assert st['cuts'] == 2*count == st['cross']
        assert st['doubles'] == count == st['paired']
        stats.update(st)
    # A full vertex acting as an old tail loses its arrow and gains capacity.
    a = {1:0, 2:0, 3:1, 4:1}
    st = Counter()
    simultaneous_phase(7, a, {(0,5),(1,6)}, set(a), {5,6}, st)
    assert 1 not in a and Counter(a.values())[1] == 3 and st['released_overload'] == 1
    stats.update(st)
    # A retired vertex has capacity three and can temporarily see four.
    a = {1:0, 2:0, 3:0}
    simultaneous_phase(5, a, {(0,4)}, set(a)|{0}, {4}, stats)
    assert Counter(a.values())[0] == 3
    assert min(stats[k] for k in ('roots','active','retired_roots','joint','released_overload',
                                 'full','moved_clean','odd','even','parallel','rings',
                                 'cuts','doubles','cross','paired','protected_two')) > 0, stats
    print("U2  Universal D+4 coloring, directed transfers and hard inputs PASS", stats['graphs'])
    print("    " + " ".join(k+"="+str(stats[k]) for k in
          ('fixed_edges','original_conflicts','final_blanks')))
    print("    " + " ".join(k+"="+str(stats[k]) for k in
          ('edges','phases','new_blanks','roots','active','moves','longest_move',
           'joint','retired_roots','released_overload','cuts','rings','parallel',
           'doubles','cross','paired','moved_clean','full','protected','protected_two')))


def one_slot_obstruction():
    arrows = {2:1,4:3,5:4,6:5,7:6}
    original = {edge(y,x):i for i,(y,x) in enumerate(arrows.items())}
    original.update({(0,5):5,(1,6):5,(2,4):5,(3,7):5})
    vertex = [5,6,0,6,1,2,3,4]
    adj = adjacency(8,original)
    for x, neighbors in enumerate(adj):
        assert len({original[edge(x,y)] for y in neighbors}) == len(neighbors)
        assert all(vertex[x] != vertex[y] for y in neighbors)
    assert all(original[edge(y,x)] == vertex[y] for y,x in arrows.items())
    assert len(set(arrows.values())) == len(arrows)
    items = sorted(original)
    candidates = []
    for mask in range(1<<len(items)):
        matching = {e for i,e in enumerate(items) if mask >> i & 1}
        covered = {v for e in matching for v in e}
        if 0 in covered or len(covered) != 2*len(matching):
            continue
        rem = sorted(set(items)-matching)
        g = adjacency(8,rem)
        if any(len(g[i]) > 2-int(i in (1,3)) for i in range(8)):
            continue
        candidates.append(matching)
        for orient in it.product((0,1), repeat=len(rem)):
            tails = [e[j] for e,j in zip(rem,orient)]
            assert set(tails) & {1,3} or len(set(tails)) < len(tails)
    assert len(candidates) == 2
    assert {(4,5),(3,7),(1,6)} in candidates
    assert {(5,6),(1,2),(3,4)} in candidates


def selection_enumeration():
    # Up to three rows. All ways to site row vertices among their own or
    # other rows' options (the lemma excludes self-options), remaining option
    # names canonical. All involutions on the used vertices. Any row can
    # additionally be paired to a private unnamed vertex.
    tested, stats = 0, Counter()
    def involutions_on(vs, rows):
        if not vs:
            yield {}
            return
        x = min(vs)
        for other in involutions_on(vs-{x},rows):
            yield other
            if x in rows:
                yield {**other,x:20+x,20+x:x}
        for z in sorted(vs-{x}):
            for other in involutions_on(vs-{x,z},rows):
                yield {**other,x:z,z:x}
    for size in range(4):
        X = set(range(size))
        for slots in it.product(range(-1,2*size), repeat=size):
            if len({s for s in slots if s>=0}) != sum(s>=0 for s in slots):
                continue
            if any(s//2 == x for x,s in enumerate(slots)):
                continue
            values = [size+i for i in range(2*size)]
            for x,position in enumerate(slots):
                if position >= 0:
                    values[position] = x
            rows = {x:values[2*x:2*x+2] for x in sorted(X)}
            for mate in involutions_on(X | set(values),X):
                if any(mate.get(y,y) == x for x in X for y in rows[x]):
                    continue
                chosen = simultaneous_choices(rows,mate,stats)
                A,B1 = activation(chosen,mate,stats)
                assert B1 == {chosen[x] for x in A}
                assert A == {x for x in X-B1 if x not in mate or mate[x] in B1}
                tested += 1
    one_slot_obstruction()
    # The one-option triangular obstruction in the audit.
    for bits in it.product((0,1), repeat=3):
        assert any(bits[i] != 1-bits[(i-1)%3] for i in range(3))
    assert min(stats[k] for k in ('parallel','rings','cuts')) > 0
    print("U3  Exhaustive small option systems and activation equations PASS", tested)


def linked_phases():
    """Force the replacement of provisional links on recursively connected walks.
    A choice of the first shared orbit everywhere would create cycles."""
    stats = Counter()
    for k in (2,3,7,17,31):
        seq = it.count()
        roots = [next(seq) for _ in range(2*k)]
        ends = [next(seq) for _ in range(2*k)]
        arrows, matching, current = {}, set(), set()
        groups = [[] for _ in range(2*k)]
        for root, cut in zip(roots,ends):
            special, donor = next(seq), next(seq)
            current.add(special)
            matching.update({edge(special,root),edge(cut,donor)})
            arrows[donor],arrows[root] = root,cut
        for i in range(k):
            # For i=0 the initial walk starts by revisiting its own component.
            # Later walks revisit i+1 already linked components.
            labels = [2*i] + list(range(0,2*i+1,2))
            if i+1 < k:
                labels.append(2*i+2)
            labels.append(2*i+1)
            nodes = [ends[labels[0]]]
            for label in labels[1:-1]:
                row = next(seq)
                groups[label].append(row)
                nodes.append(row)
            nodes.append(ends[labels[-1]])
            for x,z in zip(nodes,nodes[1:]):
                y,w = next(seq),next(seq)
                matching.add(edge(y,w))
                arrows[y],arrows[w] = x,z
                # Both options in the paired orbit are also actual full rows.
                for head in (y,w):
                    for _ in range(2):
                        arrows[next(seq)] = head
        for root,members in zip(roots,groups):
            last = root
            for i,row in enumerate(members):
                if i+1 == len(members):
                    d0 = next(seq)
                    arrows[d0] = last
                    matching.add(edge(d0,row))
                else:
                    branch = next(seq)
                    d0 = next(seq)
                    arrows[d0] = last
                    matching.add(edge(d0,branch))
                    last = branch
                    d1 = next(seq)
                    arrows[d1] = last
                    matching.add(edge(d1,row))
            if not members:
                arrows[next(seq)] = last
        size = next(seq)
        trial = Counter()
        simultaneous_phase(size,arrows,matching,set(arrows),current,trial)
        assert trial['doubles'] == k and trial['cross'] == 2*k
        assert trial['cuts'] == 2*k
        assert trial['max_skips'] == k
        assert trial['skipped_links'] == k*(k+1)//2
        stats.update(trial)
    print("U4  Interacting link paths and delayed orbit choices          PASS", stats['doubles'],
          "links,", stats['skipped_links'], "skipped candidates")


def repair_exhaustion():
    """Test U.4 on all possible connected shapes through order six.
    Count the same family independently by its rooted-tree decomposition."""
    @lru_cache(maxsize=None)
    def branches(j, n):
        # An ordered list of j nonempty rooted binary trees on n labels.
        if j == 0:
            return int(n == 0)
        return sum(comb(n,i)*rooted(i)*branches(j-1,n-i) for i in range(1,n+1))

    def unordered(j, n):
        count, rem = divmod(branches(j,n), factorial(j))
        assert rem == 0
        return count

    @lru_cache(maxsize=None)
    def rooted(n):
        # Root selectable on n labels and allowed at most two children.
        return n*sum(unordered(j,n-1) for j in range(3))

    def unicyclic(n):
        # A labeled undirected cycle, and at most one tree per cycle vertex.
        return sum(comb(n,k)*(factorial(k-1)//2) *
                   sum(comb(k,j)*branches(j,n-k) for j in range(k+1))
                   for k in range(3,n+1))

    stats = Counter()
    shapes = tests = 0
    for n in range(1,7):
        vertices = range(n)
        all_edges = list(it.combinations(vertices,2))
        seen_trees = seen_cycles = seen_roots = 0
        for size in (n-1,n):
            for candidate in it.combinations(all_edges,size):
                edges = set(candidate)
                adj = adjacency(n,edges)
                if max(map(len,adj)) > 3:
                    continue
                reached = {0}
                todo = [0]
                while todo:
                    nxt = adj[todo.pop()]-reached
                    reached.update(nxt)
                    todo.extend(nxt)
                if len(reached) < n:
                    continue
                shapes += 1
                prescriptions = [(None,None)]
                if size == n-1:
                    seen_trees += 1
                    roots = [x for x in vertices if len(adj[x]) <= 2]
                    seen_roots += len(roots)
                    prescriptions.extend(it.product(roots,range(n,n+3)))
                else:
                    seen_cycles += 1
                for root, color in prescriptions:
                    labels = list(vertices)
                    if root is not None:
                        labels[root] = color
                    out = finish_blanks(n,edges,{},edges,n,3,stats,labels)
                    assert set(out.values()) <= set(range(n,n+3))
                    check_total(n,edges,labels,out,n+3)
                    tests += 1
        # Root an unrooted tree at the prescribed label 0. Its root can
        # have three children. All other vertices have at most two.
        assert seen_trees == sum(unordered(j,n-1) for j in range(4))
        assert seen_roots == rooted(n)
        assert seen_cycles == unicyclic(n)
    assert stats['protected'] == tests-shapes and stats['protected_two'] > 0
    assert stats['odd'] > 0 and stats['even'] > 0
    print("U5  Exhaustive final repairs and independent shape counts     PASS", shapes,
          "shapes,", tests, "repairs")


if __name__ == "__main__":
    phase_exhaustion()
    universal_graphs()
    selection_enumeration()
    linked_phases()
    repair_exhaustion()
    total_color_interface()
    main()
    part_two_numbers()
    path_graphs()
    sink_probability_spaces()
    rotation_tests()
    restricted_tests()
    fixed_base_tests()
    print("PASS. All parts, exact inequalities and finite regressions. No formal proof.")
