#!/usr/bin/env python3
"""Exact, offline R1 audit. Run with Python 3.10+; no external packages."""
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random

rng = Random(150)
checks = Counter()


class DSU:
    def __init__(self, vertices):
        self.parent = {v: v for v in vertices}

    def root(self, v):
        while self.parent[v] != v:
            self.parent[v] = self.parent[self.parent[v]]
            v = self.parent[v]
        return v

    def join(self, u, v):
        a, b = self.root(u), self.root(v)
        if a == b:
            return False
        self.parent[a] = b
        return True


def verts(edges):
    return {v for ends in edges.values() for v in ends}


def adjacency(edges):
    adj = defaultdict(list)
    for e, (u, v) in edges.items():
        adj[u].append((e, v))
        adj[v].append((e, u))
    return adj


def path(adj, u, v):
    prev = {u: None}
    todo = deque([u])
    while todo:
        a = todo.popleft()
        if a == v:
            ans = []
            while prev[a] is not None:
                e, a = prev[a]
                ans.append(e)
            return ans[::-1]
        for e, b in adj[a]:
            if b not in prev:
                prev[b] = (e, a)
                todo.append(b)
    return None


def basis(edges):
    uf = DSU(verts(edges))
    tree = defaultdict(list)
    ans = []
    for e, (u, v) in edges.items():
        if uf.join(u, v):
            tree[u].append((e, v))
            tree[v].append((e, u))
        else:
            ans.append([e] + path(tree, v, u))
    return ans


def bridgeless(edges):
    return {e for cycle in basis(edges) for e in cycle} == set(edges)


def quotient(edges, contracted):
    uf = DSU(verts(edges))
    for e in contracted:
        uf.join(*edges[e])
    return {e: (uf.root(u), uf.root(v)) for e, (u, v) in edges.items() if e not in contracted}, uf


def is_flow(edges, values):
    assert set(values) == set(edges)
    boundary = Counter()
    for e, (u, v) in edges.items():
        boundary[u] ^= values[e]
        boundary[v] ^= values[e]
    return not any(boundary.values())


def checked_cover(edges, cycles):
    assert set.union(*cycles) == set(edges)
    for c in cycles:
        assert is_flow(edges, {e: int(e in c) for e in edges})
    return sum(map(len, cycles))


def ear_decomposition(edges, factor):
    remaining = set(factor)
    old = set()
    ears = []
    while remaining:
        sub = {e: edges[e] for e in sorted(remaining)}
        adj = adjacency(sub)
        start = next((v for v in sorted(old) if adj[v]), None)
        if start is None:
            start = min(verts(sub))
            old.add(start)
        chosen = None
        # Search for a path leaving the existing vertices and returning to them.
        for first, a in adj[start]:
            if a in old:
                chosen = [first]
                break
            todo = deque([(a, [first])])
            seen = {a}
            while todo and chosen is None:
                v, prefix = todo.popleft()
                for e, b in adj[v]:
                    if e == first:
                        continue
                    if b in old:
                        chosen = prefix + [e]
                        break
                    if b not in seen:
                        seen.add(b)
                        todo.append((b, prefix + [e]))
            if chosen is not None:
                break
        assert chosen is not None, (edges, remaining, old)
        ears.append(chosen)
        old.update(v for e in chosen for v in edges[e])
        remaining.difference_update(chosen)
    qgraph, uf = quotient(edges, factor)
    k = len({uf.root(v) for e in factor for v in edges[e]})
    assert len(ears) == len(factor) - len(old) + k
    prefix = set()
    for p in ears:
        q, _ = quotient(edges, prefix)
        circ = {e: q[e] for e in p}
        assert all(len(items) == 2 for items in adjacency(circ).values())
        assert len(basis(circ)) == 1
        prefix.update(p)
    return ears, k


def nowhere_zero(edges):
    cycles = basis(edges)
    for trial in range(5000):
        val = dict.fromkeys(edges, 0)
        for c in cycles:
            a = rng.randrange(1, 4)
            for e in c:
                val[e] ^= a
        if all(val.values()):
            assert is_flow(edges, val)
            return val
    # Exhaustive fallback, also handles unusual small cuts in fixtures.
    for labels in product(range(1, 4), repeat=len(cycles)):
        val = dict.fromkeys(edges, 0)
        for c, a in zip(cycles, labels):
            for e in c:
                val[e] ^= a
        if all(val.values()):
            return val
    return None


def extend_circuit(edges, val, p):
    # The edge order in p is a cyclic traversal on the current quotient.
    if len(p) == 1:
        val[p[0]] = 0
    else:
        inc = adjacency({e: edges[e] for e in p})
        u, v = edges[p[0]]
        if p[1] not in [e for e, _ in inc[v]]:
            u, v = v, u
        boundary = Counter()
        for e, a in val.items():
            x, y = edges[e]
            boundary[x] ^= a
            boundary[y] ^= a
        v, a = u, 0
        for e in p:
            a ^= boundary[v]
            val[e] = a
            x, y = edges[e]
            v = y if v == x else x
    assert is_flow(edges, val)


def improve_circuit(edges, val, p, weights=None):
    # All moves are exact cycle additions. A move of a on an outside edge
    # cannot change its zero/nonzero status if its value is outside {0,a}.
    weights = weights or dict.fromkeys(p, 1)
    total = sum(weights[e] for e in p)
    smallest = min(weights[e] for e in p)
    order = tuple(sorted(edges))
    pset = set(p)
    todo = deque([val])
    seen = {tuple(val[e] for e in order)}
    while todo:
        v = todo.popleft()
        counts = Counter()
        for e in p:
            counts[v[e]] += weights[e]
        a = min(range(4), key=lambda x: counts[x])
        if 4 * counts[a] <= total-smallest:
            ans = v.copy()
            for e in p:
                ans[e] ^= a
            return ans
        for a in range(1, 4):
            allowed = {e: ends for e, ends in edges.items() if e in pset or v[e] not in (0, a)}
            for c in basis(allowed):
                ns = v.copy()
                for e in c:
                    ns[e] ^= a
                key = tuple(ns[e] for e in order)
                if key not in seen:
                    seen.add(key)
                    todo.append(ns)
    raise AssertionError("balanced ear did not admit a support-preserving improvement")


def reverse_lift(edges, ears, initial, bits):
    prefix = set(e for p in ears for e in p)
    val = initial.copy()
    for p in reversed(ears):
        prefix.difference_update(p)
        graph, _ = quotient(edges, prefix)
        before = {e for e in val if val[e]}
        extend_circuit(graph, val, p)
        if bits == 2:
            balanced = len({sum(val[e] == a for e in p) for a in range(4)}) == 1
            checks['balanced ear repairs'] += balanced
            val = improve_circuit(graph, val, p)
            assert {e for e in val if val[e] and e not in p} == before
            assert 4 * sum(val[e] == 0 for e in p) < len(p)
        elif 2 * sum(val[e] for e in p) > len(p):
            for e in p:
                val[e] ^= 1
        assert is_flow(graph, val)
    return val


def forest_lift(edges, val, removed):
    val = val.copy()
    todo = set(removed)
    while todo:
        adj = adjacency({e:edges[e] for e in todo})
        v = next(v for v in adj if len(adj[v])==1)
        e, _ = adj[v][0]
        a = 0
        for j, (u,w) in edges.items():
            if j in val and (u==v) != (w==v):
                a ^= val[j]
        val[e] = a
        todo.remove(e)
    assert is_flow(edges, val)
    return val


def weighted_check(core, factor, weights):
    f = sum(weights[e] for e in factor)
    ears, _ = ear_decomposition(core,factor)
    base, _ = quotient(core,factor)
    val = reverse_lift(core,ears,nowhere_zero(base),2)
    remain = set(factor)
    nstar = len(verts(core))
    while remain:
        circ = basis({e:core[e] for e in sorted(remain)})[0]
        remain.difference_update(circ)
        ordered = sorted(circ,key=weights.get)
        prefix = 0
        candidates = []
        for e in ordered:
            candidates.append(weights[e]-3*prefix)
            prefix += weights[e]
        discount = max(candidates)
        i = candidates.index(discount)
        low = set(ordered[:i])
        q,_ = quotient(core,low)
        other = [e for e in circ if e not in low]
        old_support = {e for e in core if val[e] and e not in circ}
        v = improve_circuit(q,{e:val[e] for e in q},other,weights)
        val = forest_lift(core,v,low)
        assert old_support == {e for e in core if val[e] and e not in circ}
        zero = sum(weights[e] for e in circ if val[e]==0)
        assert 4*zero<=prefix-discount
        assert discount*(4**len(circ)-1)>=3*prefix
        checks['weighted circuit witnesses'] += 1
    zero = sum(weights[e] for e in factor if val[e]==0)
    m = sum(weights.values())
    length = 2*m-f+2*zero
    assert length <= 2*m-(Q(1,2)+Q(3,2*(4**nstar-1)))*f
    return length


def make_covers(edges, factor):
    ears, k = ear_decomposition(edges, factor)
    base, uf = quotient(edges, factor)
    ext = nowhere_zero(base)
    assert ext is not None
    d = len(verts(edges) - {v for e in factor for v in edges[e]})
    assert all(len(adjacency(edges)[v]) == 2 for v in verts(edges) - {v for e in factor for v in edges[e]})
    val = reverse_lift(edges, ears, ext, 2)
    a = [factor ^ {e for e in edges if val[e] not in (0, i)} for i in (1, 2, 3)]
    la = checked_cover(edges, a)
    f, m = len(factor), len(edges)
    assert la <= 2*m-f+2*sum((len(p)-1)//4 for p in ears)
    witnesses = []
    forest_charges = []
    for palette in permutations((1, 2, 3)):
        colors = {e: palette[x-1] for e, x in ext.items()}
        for color in (1, 2):
            while True:
                cycles = basis({e: ends for e, ends in base.items() if colors[e] == color})
                if not cycles:
                    break
                for e in cycles[0]:
                    colors[e] = 3
        assert is_flow(base, colors)
        r, g = sum(x == 1 for x in colors.values()), sum(x == 2 for x in colors.values())
        forest_charges.append(2*r+g)
        two = reverse_lift(edges, ears, {e: int(x in (1, 2)) for e, x in colors.items()}, 1)
        third = reverse_lift(edges, ears, {e: int(x in (1, 3)) for e, x in colors.items()}, 1)
        h = {e for e in two if two[e]}
        b = [h, h ^ factor, {e for e in third if third[e]}]
        lb = checked_cover(edges, b)
        assert lb <= m+2*r+g+sum(len(p)//2 for p in ears)
        witnesses.append((lb,b))
    assert max(forest_charges) <= 3*(k+d-1)
    assert Q(sum(forest_charges), 6) <= 3*k+d-3
    lb, b = min(witnesses,key=lambda item:item[0])
    bound = Q(11*m,6)-Q(5*f,6)+Q(len(verts(edges)),2)-Q(d,3)-Q(1,2)
    assert Q(5*la+lb,6) <= bound
    checks['factors with actual covers'] += 1
    checks['binary and group ear lifts'] += 13*len(ears)
    checks['extra ears beyond component count'] += len(ears)-k
    return min(la,lb), a, (a if la<lb else b)


def cubic_expansion(edges):
    # Input is the connected core after suppressing degree-two vertices.
    h = dict(edges)
    dummy = set()
    while True:
        adj = adjacency(h)
        v = next((v for v in sorted(adj) if len(adj[v]) > 3), None)
        if v is None:
            return h, dummy
        new = max(adj)+1
        stubs = [(e,j) for e, ends in h.items() for j in (0,1) if ends[j] == v]
        for i,j in combinations(stubs,2):
            candidate = {e:list(pair) for e,pair in h.items()}
            for e,side in (i,j):
                candidate[e][side] = new
            edge_id = max(h)+1
            candidate[edge_id] = [v,new]
            h2 = {e:tuple(pair) for e,pair in candidate.items()}
            if bridgeless(h2):
                h = h2
                dummy.add(edge_id)
                break
        else:
            raise AssertionError("no valid cubic expansion")


def perfect_matchings(h):
    adj = adjacency(h)
    def rec(remaining, matching):
        if not remaining:
            yield frozenset(matching)
            return
        v = min(remaining,key=lambda a:sum(b in remaining for e,b in adj[a]))
        for e,b in adj[v]:
            if b in remaining and b != v:
                yield from rec(remaining-{v,b}, matching+[e])
    return list(rec(set(adj),[]))


def odd5(q, roots):
    vs = sorted(roots)
    for mask in range(1,1 << (len(vs)-1)):
        subset = {v for i,v in enumerate(vs) if mask >> i & 1}
        if sum((u in subset) != (v in subset) for u,v in q.values()) in (1,3):
            return False
    return True


def distribution(h, match):
    # Phase-I simplex with rational entries and Bland pivots. Rows prescribe
    # the 1/3 edge marginals. Vertex sums force the probabilities to sum to 1.
    edges = list(h)
    n,m = len(edges), len(match)
    rows = [[Q(e in mm) for mm in match]+[Q(i == j) for j in range(n)]+[Q(1,3)]
            for i,e in enumerate(edges)]
    basic = list(range(m,m+n))
    costs = [Q(0)]*m+[Q(1)]*n
    while True:
        active = [i for i in range(n) if costs[basic[i]]]
        enter = next((j for j in range(m+n) if costs[j]-sum(rows[i][j] for i in active)<0),None)
        if enter is None:
            break
        candidates = [i for i in range(n) if rows[i][enter]>0]
        leave = min(candidates,key=lambda i:(rows[i][-1]/rows[i][enter],basic[i]))
        p = rows[leave][enter]
        rows[leave] = [x/p for x in rows[leave]]
        for i in range(n):
            mult = rows[i][enter]
            if i != leave and mult:
                rows[i] = [x-mult*y for x,y in zip(rows[i],rows[leave])]
        basic[leave] = enter
    assert all(not rows[i][-1] for i,j in enumerate(basic) if j>=m)
    dist = [(match[j],rows[i][-1]) for i,j in enumerate(basic) if j<m and rows[i][-1]]
    assert all(w>0 for _,w in dist) and sum(w for _,w in dist)==1
    assert all(sum(w for mm,w in dist if e in mm)==Q(1,3) for e in h)
    return dist


def ring(seq):
    return list(zip(seq,seq[1:]+seq[:1]))


def gp(n,k):
    return ring(list(range(n)))+[(i+n,(i+k)%n+n) for i in range(n)]+[(i,i+n) for i in range(n)]


def flower(n):
    spokes = [(4*i,4*i+j) for i in range(n) for j in (1,2,3)]
    return spokes+ring([4*i+1 for i in range(n)])+ring([4*i+2 for i in range(n)]+[4*i+3 for i in range(n)])


def fixtures():
    p = gp(5,2)
    yield 'Petersen', p, {}
    yield 'Blanusa I', ring(list(range(17)))+[(0,5),(1,17),(2,14),(3,8),(4,17),(6,11),(7,17),(9,13),(10,15),(12,16)], {}
    yield 'Blanusa II', ring(list(range(5)))+ring(list(range(8,13)))+ring([5,6,7,13,14,15])+[(16,0),(16,12),(16,17),(17,3),(17,9),(2,5),(6,4),(7,1),(15,10),(8,14),(11,13)], {}
    yield 'Flower J5', flower(5), {}
    yield 'Flower J7', flower(7), {}
    common = [(1,2),(1,3),(1,10),(2,4),(3,6),(3,7),(4,5),(4,7),(5,6),(5,8),(7,11),(8,13),(8,15),(9,10),(9,12),(9,15),(10,14),(11,12),(11,16),(12,13),(13,14),(14,22),(15,18),(16,19),(16,20),(17,18),(17,20),(18,19),(19,21),(20,22),(21,22)]
    yield 'Loupekine I', common+[(2,21),(6,17)], {}
    yield 'Loupekine II', common+[(2,17),(6,21)], {}
    for n,k in [(6,2),(7,2),(8,3),(9,2),(10,3)]:
        yield f'GP({n},{k})',gp(n,k),{}
    yield 'parallel triple',[(0,1)]*3,{}
    yield 'digons / 2-cut',[(0,1),(0,1),(2,3),(2,3),(0,2),(1,3)],{}
    yield 'triangular cyclic 3-cut',gp(3,1),{}
    yield 'K5',list(combinations(range(5),2)),{}
    yield 'K3,4',[(i,j+3) for i in range(3) for j in range(4)],{}
    yield 'bouquet',[(0,0)]*5,{}
    yield 'Petersen with loops',p+[(0,0),(2,2),(3,3)],{}
    yield 'wheel',ring(list(range(7)))+[(i,7) for i in range(7)],{}
    yield 'weighted Petersen',p,{0:2,3:3,7:9,10:4}
    yield 'uniform subdivision',gp(3,1),dict.fromkeys(range(9),4)
    yield 'subdivided K5',list(combinations(range(5),2)),{0:2,1:3,2:4,4:7}
    yield 'subdivided bouquet',[(0,0)]*4,{0:4,1:5,3:3}


def five_circuits(edges):
    adj = adjacency(edges)
    circles = set()
    for start in adj:
        def visit(v, used_vertices, used_edges):
            if len(used_vertices)==5:
                for e,w in adj[v]:
                    if w==start:
                        circles.add(frozenset(used_edges+[e]))
                return
            for e,w in adj[v]:
                if w>start and w not in used_vertices:
                    visit(w,used_vertices|{w},used_edges+[e])
        visit(start,{start},[])
    nodes = {c:{v for e in c for v in edges[e]} for c in circles}
    return [c for c in circles if all(d==c or nodes[c].isdisjoint(nodes[d]) for d in circles)]


def audit_graph(name, pairs, weights, supplied=None):
    core = dict(enumerate(pairs))
    assert bridgeless(core) and all(len(v)>=3 for v in adjacency(core).values())
    if supplied is None:
        h, dummy = cubic_expansion(core)
    else:
        h,dummy,dist = supplied
    assert all(len(v)==3 for v in adjacency(h).values())
    s = 2*len(core)-3*len(verts(core))
    assert len(dummy)==s
    graph, paths = {}, {}
    next_v = max(verts(core))+1
    for e,(u,v) in core.items():
        size = weights.get(e,1)
        seq = [u]+list(range(next_v,next_v+size-1))+[v]
        next_v += size-1
        paths[e] = []
        for x,y in zip(seq,seq[1:]):
            key = len(graph)
            graph[key] = (x,y)
            paths[e].append(key)
    m, n2 = len(graph),len(graph)-len(core)
    if supplied is None:
        dist = distribution(h,perfect_matchings(h))
    assert sum(w for _,w in dist)==1 and all(sum(w for mm,w in dist if e in mm)==Q(1,3) for e in h)
    mean_f = mean_d = mean_a_loss = Q(0)
    longest = max((set(h)-mm-dummy for mm,_ in dist),key=lambda f:sum(len(paths[e]) for e in f))
    weighted_length = weighted_check(core,longest,{e:len(paths[e]) for e in core})
    best = weighted_length
    cube_records = []
    isolated = five_circuits(h)
    for mm,w in dist:
        bar = set(h)-mm
        qh,uf = quotient(h,bar)
        assert odd5(qh,{uf.root(v) for v in verts(h)})
        f = {i for e in bar-dummy for i in paths[e]}
        d = len(verts(graph)-{v for i in f for v in graph[i]})
        assert len(verts(core)-{v for e in bar-dummy for v in core[e]}) == 0
        mean_f += w*len(f)
        mean_d += w*d
        cover_len, _, _ = make_covers(graph,f)
        best = min(best,cover_len)
        _, cubic_a, shortest = make_covers(h,bar)
        num_n = sum(c<=bar for c in isolated)
        cube_records.append((w, cubic_a, shortest, num_n))
        projected = [{i for e in c-dummy for i in paths[e]} for c in cubic_a]
        projected_len = checked_cover(graph,projected)
        best = min(best,projected_len)
        mult = {e:sum(e in c for c in cubic_a) for e in h}
        assert all(mult[e]==2 for e in mm)
        loss = sum(mult[e] for e in dummy)
        assert loss >= s+len(dummy & mm)
        assert projected_len == sum(map(len,cubic_a))-loss+sum((weights.get(e,1)-1)*mult[e] for e in core)
        mean_a_loss += w*loss
    best_b = min((c for _,_,c,_ in cube_records),key=lambda c:sum(map(len,c)))
    expected_n = sum(w*n_j for w,_,_,n_j in cube_records)
    assert expected_n<=Q(len(h),45)
    expected_projected = Q(0)
    for w, a, _, n_j in cube_records:
        a_len, b_len = checked_cover(h,a), checked_cover(h,best_b)
        assert Q(a_len+2*b_len,3) <= Q(14*len(h),9)+Q(2*n_j,3)
        pa = [{i for e in c-dummy for i in paths[e]} for c in a]
        pb = [{i for e in c-dummy for i in paths[e]} for c in best_b]
        length_a, length_b = checked_cover(graph,pa), checked_cover(graph,pb)
        expected_projected += w*Q(length_a+2*length_b,3)
        best = min(best,length_a,length_b)
        checks['explicit cubic mixture witnesses'] += 1
    assert expected_projected<=Q(212*m+62*s+178*n2,135)
    assert mean_f == Q(2*m,3) and mean_d == Q(n2,3)
    assert mean_a_loss >= Q(4*s,3)
    ear_bound = Q(29*m+n2,18)-Q(s,6)-Q(1,2)
    projected_bound = Q(212*m+62*s+178*n2,135)
    assert best <= ear_bound and best <= projected_bound, (name,best,ear_bound,projected_bound)
    gap = Q(5*m,3)-best
    exponent = 24*gap-12
    assert exponent.denominator==1 and exponent>=0
    assert m<gap*2**int(exponent)
    assert (1 << (25*(5*m-3*best)-36)) > m**3
    if n2==0:
        assert best <= Q(2434*m,1521)-Q(62,169)
    print(f'{name:25} m={m:3}  n2={n2:2}  excess={s:2}  support={len(dist):2}  witnessed length={best}')
    checks['graphs'] += 1


def crossover_fixture():
    # A 54-vertex prism, contracted along five edges, has s/m=5/76.
    # An explicit Hamilton cycle supplies three perfect matchings marginal 1/3.
    base = dict(enumerate(gp(27,1)))
    contracted = {54+i for i in (0,5,10,15,20)}
    q,_ = quotient(base,contracted)
    real = list(q)
    index = {e:i for i,e in enumerate(real+sorted(contracted))}
    h = {index[e]:ends for e,ends in base.items()}
    cycle_vertices = list(range(27))+list(range(53,26,-1))
    by_pair = {frozenset(ends):e for e,ends in h.items()}
    cycle = [by_pair[frozenset(ends)] for ends in ring(cycle_vertices)]
    match = [set(cycle[::2]),set(cycle[1::2]),set(h)-set(cycle)]
    for mm in match:
        assert all(len(items)==1 for items in adjacency({e:h[e] for e in mm}).values())
        assert 2*len(mm)==len(verts(h))
    assert Q(2,31)<Q(5,76)<Q(1,15)
    return ('near-crossover prism', [q[e] for e in real], {},
            (h,{index[e] for e in contracted},[(mm,Q(1,3)) for mm in match]))


def exact_algebra():
    base, cubic, slope = Q(29,18), Q(212,135), Q(62,135)
    w, z = Q(124,169),Q(45,169)
    assert w+z==1 and -w/6+z*slope==0
    c = w*base+z*cubic
    assert c == Q(2434,1521) and base-c == Q(11,1014)
    assert w/2 == Q(62,169)
    x = Q(11,169)
    assert base-x/6 == cubic+slope*x == c
    assert Q(212,135)-Q(10,9)==slope
    assert Q(26,9)-cubic==Q(178,135)
    assert w/18+z*Q(178,135)==Q(596,1521)
    assert c-Q(8,5)==Q(2,7605)
    assert Q(1,15)-Q(2,31)==Q(1,465)
    for j in range(1,40):
        weights = [4**i for i in range(j)]
        partial = 0
        for weight in weights:
            assert weight-3*partial==1
            partial += weight
        assert 3*partial==4**j-1
    # Pure circuits and unions of pure circuits have gap 2m/3.
    for m in range(1,30):
        gap = Q(2*m,3)
        assert m < gap*2**int(24*gap-12)
    for l in range(1,5):
        rem = (l-1)%4+1
        assert Q(5*rem+(l%2),12)>=Q(1,2)
        assert (l+4-1)//4==(l-1)//4+1
        assert (l+4)//2==l//2+2
    # Fixed-flow LP: exterior counts per component (1,1,1); three length-5
    # components for one length-9. All injective rank-two maps into F_2^3.
    form_types = {}
    for a,b in permutations(range(1,8),2):
        plane = {0,a,b,a^b}
        weights = tuple(sorted(v.bit_count() for v in plane if v))
        def local(l):
            return min(sum((l//4+int(v==0))*(t^v).bit_count() for v in plane)
                       for t in range(8) if t not in plane)
        val = Q(sum(weights)+Q(3*local(5)+local(9),4),9)
        form_types[weights] = val
    assert min(form_types.values())==base
    assert set(form_types)=={(1,1,2),(1,2,3),(2,2,2)}
    for l in (5,9):
        word = next(p for p in product(range(4),repeat=l)
                    if all(p[i]!=p[i-1] for i in range(l))
                    and sorted(Counter(p).values()) == [l//4]*3+[l//4+1])
        assert all((word[i]^word[i-1])!=0 for i in range(l))
    # Four or more nonconstant global coordinates already cost too much
    # on the old abstract ray, even before adding constant coordinates.
    four_rows = 4*(2+Q(3*2+4,4))
    assert four_rows/9>base
    # A four-rim wheel with fixed spoke values can force all four partial
    # sums. The repair must be allowed to change some spoke values.
    wheel = dict(enumerate(ring(list(range(4)))+[(i,4) for i in range(4)]))
    partial = [0,1,3,2]
    v = dict(enumerate(partial+[partial[i]^partial[i-1] for i in range(4)]))
    assert is_flow(wheel,v)
    assert all(any((v[e]^shift)==0 for e in range(4)) for shift in range(4))
    fixed = improve_circuit(wheel,v,list(range(4)))
    assert is_flow(wheel,fixed) and all(fixed.values())
    assert any(v[e]!=fixed[e] for e in range(4,8))
    print('Exact dual, primal, residue classes and all 42 rank-two maps passed.')


if __name__ == '__main__':
    exact_algebra()
    for fixture in fixtures():
        audit_graph(*fixture)
    audit_graph(*crossover_fixture())
    print('Verified:', dict(checks))
