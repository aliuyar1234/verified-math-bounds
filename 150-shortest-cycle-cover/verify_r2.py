#!/usr/bin/env python3
"""Round 2 exact arithmetic and constructive graph checks. Python 3.10+."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, permutations
from random import Random

import verify_r1 as r

rng = Random(15002)
checks = Counter()


def pentagons(graph):
    adj = r.adjacency(graph)
    result = set()
    for start in adj:
        def visit(v, vertices, edges):
            for e, w in adj[v]:
                if len(vertices) == 5:
                    if w == start:
                        result.add(frozenset(edges + [e]))
                elif w > start and w not in vertices:
                    visit(w, vertices | {w}, edges + [e])
        visit(start, {start}, [])
    return result


def factor_data(h, mm, all5):
    factor = set(h) - mm
    circuits = r.basis({e: h[e] for e in factor})
    owner = {v: i for i, c in enumerate(circuits) for e in c for v in h[e]}
    q = {e: (owner[u], owner[v]) for e, (u, v) in h.items() if e in mm}
    types = list(map(len, circuits))
    friends = {}
    witness = {}
    for i, c in enumerate(circuits):
        if len(c) != 5:
            continue
        others = [p for p in all5 if p != set(c) and p.intersection(c)]
        if not others:
            types[i] = 'N'
            continue
        types[i] = 'U'
        friends[i] = set()
        for p in others:
            for j in {owner[v] for e in p for v in h[e]} - {i}:
                friends[i].add(j)
                if len(circuits[j]) == 5:
                    cross = {e for e in p & mm if set(q[e]) == {i, j}}
                    if len(cross) == 2:
                        witness[i, j] = cross
        assert friends[i]
    choice = {i: min(neighbors, key=lambda j: (j in friends, j)) for i, neighbors in friends.items()}
    paired = [(i, j, witness[i, j]) for i, j in choice.items() if i < j and choice.get(j) == i]
    return factor, circuits, q, types, paired


def good_flow(h, mm, circuits, q, types, paired):
    base_cycles = r.basis(q)
    pair_nodes = {k for i, j, _ in paired for k in (i, j)}
    borders = [set(e for e, ends in q.items() if i in ends) for i in range(len(circuits))]
    for _ in range(60000):
        val = dict.fromkeys(q, 0)
        for cycle in base_cycles:
            x = rng.randrange(1, 4)
            for e in cycle:
                val[e] ^= x
        if not all(val.values()):
            continue
        newtypes = types.copy()
        zeros = []
        for i, c in enumerate(circuits):
            # One matching stub at every cubic vertex. The basis traversal
            # begins with the chord, followed by the path from its end.
            u, _ = h[c[0]]
            prev = 0
            labels = []
            for e in c:
                stub = next(f for f in borders[i] if u in h[f])
                prev ^= val[stub]
                labels.append(prev)
                a, b = h[e]
                u = b if u == a else a
            assert prev == 0
            counts = [labels.count(x) for x in range(4)]
            z = min(counts)
            if 4*z >= len(c) or (types[i] == 'U' and i not in pair_nodes and z):
                break
            if len(c) == 6 and len({val[e] for e in borders[i]}) == 3 and len({v % 2 for v in counts}) != 1:
                break
            for e, x in zip(c, labels):
                val[e] = x ^ counts.index(z)
            zeros.append(z)
        else:
            for i, j, interior in paired:
                nzero = zeros[i] + zeros[j]
                # Other chords of this subgraph count twice on its boundary.
                boundary = (borders[i] | borders[j]) - interior
                if nzero > 1 or (nzero and len({val[e] for e in boundary}) == 3):
                    break
                for k in (i, j):
                    newtypes[k] = 'P2' if zeros[k] else 'P1'
            else:
                assert r.is_flow(h, val)
                return val, newtypes
    raise AssertionError(('good-flow search exhausted', types, paired))


def charge_a(t, n):
    return 2*n + (0 if t in ('U', 'P1') else 2*((n-1)//4))


def charge_b(t, n):
    return F(3*n, 2) + n//2 + {2: 1, 4: 2, 6: 2, 'P2': 2}.get(t, 3)


def ownership(h, dummy):
    parent = {}
    incident = r.adjacency({e: h[e] for e in dummy})
    for root in incident:
        if root in parent:
            continue
        parent[root] = None
        stack = [root]
        while stack:
            v = stack.pop()
            for e, w in incident[v]:
                if w not in parent:
                    parent[w] = e
                    stack.append(w)
    result = {e: v for v, e in parent.items() if e is not None}
    assert set(result) == dummy
    return result


def projected_cover_a(h, factor, dummy, val, marked):
    for c in marked:
        low = dummy.intersection(c)
        assert low and set(c) - low
        q, _ = r.quotient(h, low)
        old = {e for e in h if e not in c and val[e]}
        real = [e for e in c if e not in low]
        f = r.improve_circuit(q, {e: val[e] for e in q}, real)
        val = r.forest_lift(h, f, low)
        assert old == {e for e in h if e not in c and val[e]}
        assert all(val[e] for e in real)
    return [factor ^ {e for e in h if val[e] not in (0, x)} for x in (1, 2, 3)]


def b_covers(h, q, factor, circuits, dummy, active, val):
    compressed, uf = r.quotient(q, active)
    rank = len(circuits) - len({uf.root(i) for i in range(len(circuits))})
    assert len(active) <= 5*rank
    tree, ds = set(), r.DSU(range(len(circuits)))
    for e in sorted(active):
        if ds.join(*q[e]):
            tree.add(e)
    for palette in permutations((1, 2, 3)):
        colors = {e: palette[val[e]-1] for e in compressed}
        assert r.is_flow(compressed, colors)
        for x in (1, 2):
            while cycles := r.basis({e: ends for e, ends in compressed.items() if colors[e] == x}):
                for e in cycles[0]:
                    colors[e] = 3
        colors.update(dict.fromkeys(active-tree, 0))
        colors = r.forest_lift(q, colors, tree)
        assert all(colors[e] for e in set(q)-active)
        for c in circuits:
            # Restore on a quotient with the other factor circuits still
            # contracted. The matching labels now supply the vertex demands.
            u, _ = h[c[0]]
            prev = 0
            for e in c:
                stub = next(f for f in q if u in h[f])
                prev ^= colors[stub]
                colors[e] = prev
                a, b = h[e]
                u = b if u == a else a
            assert prev == 0
        assert r.is_flow(h, colors)
        first = {e for e in h if colors[e] in (1, 2)}
        third = {e for e in h if colors[e] in (1, 3)}
        for c in circuits:
            real = set(c)-dummy
            if 2*len(third & real) > len(real):
                third.symmetric_difference_update(c)
        yield [first, first ^ factor, third], rank


def two_rows(m, n2, s):
    return F(29*m+n2, 18)-F(s, 6)-F(1, 2), F(212*m+88*n2+59*s, 135)


def audit(name, pairs, weights, supplied=None):
    core = dict(enumerate(pairs))
    if supplied is None:
        h, dummy = r.cubic_expansion(core)
        dist = r.distribution(h, r.perfect_matchings(h))
    else:
        h, dummy, dist = supplied
    assert r.bridgeless(core) and all(sum(p for mm,p in dist if e in mm)==F(1,3) for e in h)
    all5 = pentagons(h)
    isolated = [p for p in all5 if not any(p != t and p & t for t in all5)]
    owners = ownership(h, dummy)
    n2 = sum(v-1 for v in weights.values())
    m, s = len(core)+n2, len(dummy)
    measured = F(0)
    cubic_mixture = F(0)
    selected_mean = F(0)
    selected_prob = F(0)
    for mm, prob in dist:
        factor, circuits, q, types, paired = factor_data(h, mm, all5)
        val, types = good_flow(h, mm, circuits, q, types, paired)
        marked = [c for c, t in zip(circuits, types) if t == 'N' and dummy.intersection(c)]
        active = {e for e in dummy & mm if any(t == 'N' and any(owners[e] in h[f] for f in c)
                                                for t, c in zip(types, circuits))}
        assert all(q[e][0] != q[e][1] for e in active)
        a = projected_cover_a(h, factor, dummy, val.copy(), marked)
        real_a = [c-dummy for c in a]
        la = r.checked_cover(core, real_a)
        estimate_a = sum(charge_a(t, len(c)) for c, t in zip(circuits, types))
        assert la <= estimate_a-s-len(dummy & mm)-2*len(marked)
        estimate_b = sum(charge_b(t, len(c)) for c, t in zip(circuits, types))
        ext_a = sum((length-1)*sum(e in c for c in a) for e, length in weights.items())
        lens, weighted_lens = [], []
        for b, rank in b_covers(h, q, factor, circuits, dummy, active, val):
            projected = [c-dummy for c in b]
            length = r.checked_cover(core, projected)
            lens.append(length)
            weighted_lens.append(length+sum((length_e-1)*sum(e in c for c in b) for e, length_e in weights.items()))
            checks['palette covers'] += 1
        assert F(sum(lens), 6) <= estimate_b-s-rank, (name, types, active, rank, lens, estimate_b)
        measured += prob*(la+ext_a+2*F(sum(weighted_lens), 6))/3
        # Independently use the uncontracted published construction, with its
        # unused forest component whenever the factor has an isolated pentagon.
        raw = [r.checked_cover(h, b) for b, _ in b_covers(h,q,factor,circuits,set(),set(),val)]
        nj = types.count('N')
        assert F(sum(raw),6) <= estimate_b-3*bool(nj)
        raw_a = [factor ^ {e for e in h if val[e] not in (0,x)} for x in (1,2,3)]
        cubic_mixture += prob*(r.checked_cover(h,raw_a)+2*F(sum(raw),6))/3
        selected_mean += prob*nj
        selected_prob += prob*bool(nj)
        checks['factor cases'] += 1
        checks['marked pentagons'] += len(marked)
        checks['contracted matching edges'] += len(active)
        checks['contracted rank'] += rank
        checks['paired blocks'] += len(paired)
        checks['unpaired U'] += types.count('U')
        checks['six circuits'] += types.count(6)
    assert selected_mean <= F(len(isolated),6)
    assert cubic_mixture <= F(14*len(h),9)+F(2,3)*selected_mean-2*selected_prob
    assert cubic_mixture <= max(F(14*len(h),9),F(212*len(h),135)-F(1,3))
    ear, projected = two_rows(m,n2,s)
    assert measured <= projected, (name, measured, projected)
    best = min(ear, measured)
    assert best <= F(2347*m,1467)+F(118*n2,163*18)+F(45*88*n2,163*135)-F(59,163)
    checks['graphs'] += 1
    print(f'{name:27} factors {len(dist):2}   verified projected mean {measured}', flush=True)


def planted():
    # Inflate K6 to six globally isolated pentagons. Its five one-factors
    # and the all-spoke matching have uniform marginals after lifting.
    base = []
    for k in range(5):
        base.append([(5,k),((k+1)%5,(k-1)%5),((k+2)%5,(k-2)%5)])
    h = dict(enumerate([pair for i in range(6) for pair in r.ring(list(range(5*i,5*i+5)))]))
    groups = []
    for k, group in enumerate(base):
        ids = set()
        for u,v in group:
            ids.add(len(h))
            h[len(h)] = (5*u+k,5*v+k)
        groups.append(ids)
    outer = set.union(*groups)
    dist = [(outer,F(1,6))]
    for k, group in enumerate(groups):
        mm = group | {5*i+(k+j)%5 for i in range(6) for j in (1,3)}
        assert len(mm)==15 and len(r.verts({e:h[e] for e in mm}))==30
        dist.append((mm,F(1,6)))
    for name, dummy in [('pentagon K6',set()),('pentagon hub / forest',{0,1,6,30,31,32,33,34,35,36})]:
        q, _ = r.quotient(h,dummy)
        real = list(q)
        idx = {e:i for i,e in enumerate(real+sorted(dummy))}
        yield (name,[q[e] for e in real],{},({idx[e]:edge for e,edge in h.items()},
                {idx[e] for e in dummy},[({idx[e] for e in mm},p) for mm,p in dist]))


def weighted_distribution(h, y):
    match = r.perfect_matchings(h)
    edges = list(h)
    n, m = len(edges), len(match)
    rows = [[F(e in mm) for mm in match]+[F(i==j) for j in range(n)]+[y[e]]
            for i,e in enumerate(edges)]
    basic = list(range(m,m+n))
    while True:
        active = [i for i in range(n) if basic[i]>=m]
        col = next((j for j in range(m+n) if int(j>=m)-sum(rows[i][j] for i in active)<0),None)
        if col is None:
            break
        candidates = [i for i in range(n) if rows[i][col]>0]
        pivot = min(candidates,key=lambda i:(rows[i][-1]/rows[i][col],basic[i]))
        factor = rows[pivot][col]
        rows[pivot] = [v/factor for v in rows[pivot]]
        for k,row in enumerate(rows):
            if k != pivot and row[col]:
                rows[k] = [v-row[col]*z for v,z in zip(row,rows[pivot])]
        basic[pivot] = col
    assert all(not rows[i][-1] for i,j in enumerate(basic) if j>=m)
    dist = [(match[j],rows[i][-1]) for i,j in enumerate(basic) if j<m and rows[i][-1]]
    assert sum(w for _,w in dist)==1
    assert all(sum(w for mm,w in dist if e in mm)==y[e] for e in h)
    return dist


def cyclic_audit(h):
    # Explicitly check every separating edge set of size at most three in
    # these cubic fixtures, including nonminimal separating sets.
    n = len(r.verts(h))
    for k in (1,2,3):
        for cut in combinations(h,k):
            ds = r.DSU(r.verts(h))
            for e,(u,v) in h.items():
                if e not in cut:
                    ds.join(u,v)
            sizes = sorted(Counter(ds.root(v) for v in ds.parent).values())
            if len(sizes)>1 and sizes != [1,n-1]:
                return False
    all5 = pentagons(h)
    ps = [p for p in all5 if not any(t!=p and t&p for t in all5)]
    groups = {v:i for i,p in enumerate(ps) for e in p for v in h[e]}
    rims = set().union(*ps)
    ports = [set() for _ in ps]
    links, outside = set(),set()
    for e,(u,v) in h.items():
        if e in rims:
            continue
        if u in groups:
            ports[groups[u]].add(e)
        if v in groups:
            ports[groups[v]].add(e)
        if u in groups and v in groups:
            assert groups[u] != groups[v]
            links.add(e)
        elif u not in groups and v not in groups:
            outside.add(e)
    adj = r.adjacency(h)
    outnodes = [{v for e in pp for v in h[e] if v not in groups} for pp in ports]
    dirty = r.verts({e:h[e] for e in outside})
    clean = [i for i,ns in enumerate(outnodes) if len(ns)==5 and ns.isdisjoint(dirty)]
    assert len(clean)>=len(ps)-2*len(links)-4*len(outside)
    targets = []
    used = set()
    for i in clean:
        if used.isdisjoint(outnodes[i]):
            targets.append(i)
            used.update(outnodes[i])
    assert 11*len(targets)>=len(clean)
    y = dict.fromkeys(h,F(1,3))
    for e in links:
        y[e]=F(1,5)
    for i in targets:
        cycle = r.basis({e:h[e] for e in ps[i]})[0]
        lowvertices = set(h[cycle[0]])
        for f in ports[i]:
            if set(h[f]) & lowvertices:
                continue
            y[f]=F(3,5)
            v=next(v for v in h[f] if v not in groups)
            for e,_ in adj[v]:
                if e!=f:
                    y[e]=F(1,5)
    for p in ps:
        c = r.basis({e:h[e] for e in p})[0]
        u = h[c[0]][0]
        demand = []
        for e in c:
            f=next(f for f,_ in adj[u] if f not in p)
            demand.append(1-y[f])
            a,b=h[e]
            u=b if a==u else a
        last=sum((-1)**k*v for k,v in enumerate(demand))/2
        for e,b in zip(c,demand):
            last=b-last
            y[e]=last
    assert min(y.values())>=F(1,5)
    assert all(sum(y[e] for e,_ in inc)==1 for inc in adj.values())
    dist = weighted_distribution(h,y)
    actual = sum(w*sum(p.isdisjoint(mm) for p in ps) for mm,w in dist)
    cap = sum(min((sum(y[e] for e in pp)-1)/4,min(y[e] for e in pp)) for pp in ports)
    assert actual<=cap<=F(n,40)-F(len(links),20)-F(len(outside),60)-F(len(targets),30)
    assert cap<=F(27*n,1100)
    # Construct the published pair on every matching in this NEW distribution.
    mean = F(0)
    for mm,w in dist:
        factor,cs,q,ts,paired = factor_data(h,mm,all5)
        val,ts=good_flow(h,mm,cs,q,ts,paired)
        cover_a=[factor ^ {e for e in h if val[e] not in (0,x)} for x in (1,2,3)]
        aa=r.checked_cover(h,cover_a)
        bb=sum(r.checked_cover(h,b) for b,_ in b_covers(h,q,factor,cs,set(),set(),val))
        mean+=w*(aa+F(bb,3))/3
        checks['tilted matching cases']+=1
    assert mean<=F(3877*len(h),2475)
    checks['tilted graph checks']+=1
    checks['tilt centers']+=len(targets)
    return True


def weighted_witness(core, weights, supplied=None):
    if supplied is None:
        h, dummy = r.cubic_expansion(core)
        dist = r.distribution(h,r.perfect_matchings(h))
    else:
        h,dummy,dist=supplied
    costs = {e:weights.get(e,1) for e in core}
    factor=max((set(h)-mm-dummy for mm,_ in dist),key=lambda f:sum(costs[e] for e in f))
    q,_=r.quotient(core,factor)
    val=r.reverse_lift(core,r.ear_decomposition(core,factor)[0],r.nowhere_zero(q),2)
    remain=set(factor)
    while remain:
        c=r.basis({e:core[e] for e in sorted(remain)})[0]
        remain.difference_update(c)
        j=len(c)
        k=max(1,2**max(0,j-1)-3)
        total=sum(costs[e] for e in c)
        before={e for e in core if e not in c and val[e]}
        # A finite search among support-preserving cycle switches; each
        # fixture returns a flow witnessing the claimed local inequality.
        todo=deque([val])
        seen={tuple(val[e] for e in core)}
        while todo:
            cur=todo.popleft()
            counts=[sum(costs[e] for e in c if cur[e]==a) for a in range(4)]
            if (total-4*min(counts))*k>=total:
                val=cur.copy()
                a=counts.index(min(counts))
                for e in c:
                    val[e]^=a
                break
            for b in (1,2,3):
                allowed={e:v for e,v in core.items() if e in c or cur[e] not in (0,b)}
                for cycle in r.basis(allowed):
                    z=cur.copy()
                    for e in cycle:
                        z[e]^=b
                    key=tuple(z[e] for e in core)
                    if key not in seen:
                        seen.add(key)
                        todo.append(z)
        else:
            raise AssertionError('weighted fixture search exhausted')
        assert r.is_flow(core,val) and before=={e for e in core if e not in c and val[e]}
        checks['weighted circuit witnesses']+=1
    cover=[factor ^ {e for e in core if val[e] not in (0,x)} for x in (1,2,3)]
    r.checked_cover(core,cover)
    m=sum(costs.values())
    length=sum(costs[e] for part in cover for e in part)
    g=F(5*m,3)-length
    v=len(r.verts(core))
    assert m<=3*g*max(1,2**(v-1)-3)
    s=len(dummy)
    eargap=F(len(core),18)+F(s,6)+F(1,2)
    g=max(g,eargap)
    assert v<=12*g-6-F(7*s,3)
    # Integer exponents suffice to test the combined logarithmic inequality.
    assert 2*m<=3*g*2**v
    checks['weighted graphs']+=1


def cyclic_center_fixture():
    pairs=[e for i in range(3) for e in r.ring(list(range(5*i,5*i+5)))]
    pairs.extend((5*i+j,15+j) for i in range(3) for j in range(5))
    return 'pentagons around K3,5',pairs,{}


def mixed_merge_audit():
    # The first factor pentagon meets five distinct blocks. The next two
    # pentagons have a 1-edge / 2-edge intersection witness through two links.
    lengths = [5,5,5,6,4,2,7,8]
    blocks = []
    pos = 0
    for length in lengths:
        blocks.append(list(range(pos,pos+length)))
        pos += length
    rims = [edge for vv in blocks for edge in r.ring(vv)]
    fixed = [(blocks[1][0],blocks[2][0]),(blocks[1][1],blocks[2][2])]
    fixed += [(blocks[0][i],blocks[j][k]) for i,(j,k) in enumerate([(1,2),(3,0),(4,0),(5,0),(6,0)])]
    free = sorted(set(range(pos))-{v for edge in fixed for v in edge})
    tags = set()
    for _ in range(1200):
        rng.shuffle(free)
        match_edges = fixed+list(zip(free[::2],free[1::2]))
        h=dict(enumerate(rims+match_edges))
        mm=set(range(pos,len(h)))
        if not r.bridgeless(h):
            continue
        block_of = {v:i for i, block in enumerate(blocks) for v in block}
        matching_quotient = {e:(block_of[u],block_of[v]) for e,(u,v) in h.items() if e in mm}
        if not r.odd5(matching_quotient, range(len(blocks))):
            continue
        factor,cs,q,types,paired = factor_data(h,mm,pentagons(h))
        if not paired or 'N' not in types:
            continue
        val,types=good_flow(h,mm,cs,q,types,paired)
        for e in range(pos+2,pos+7):
            i,j=q[e]
            if types[i]!='N' and types[j]!='N':
                continue
            neighbor = j if types[i] == 'N' else i
            other = types[neighbor]
            partners = {a:b for a,b,_ in paired} | {b:a for a,b,_ in paired}
            if other == 'P1' and types[partners[neighbor]] == 'P2':
                other='P1 with P2 partner'
            dummy={e}
            core,_=r.quotient(h,dummy)
            budget=sum(charge_b(t,len(c)) for t,c in zip(types,cs))
            results=[r.checked_cover(core,[c-dummy for c in b]) for b,rank in b_covers(h,q,factor,cs,dummy,dummy,val)]
            assert F(sum(results),6)<=budget-2
            tags.add(other)
            checks['mixed marked-edge palettes']+=6
        if {2,4,6,'P1 with P2 partner','P2'}<=tags:
            break
    assert {2,4,6}<=tags and ('P2' in tags or 'P1 with P2 partner' in tags),tags
    print('Merged-neighbor types:',sorted(map(str,tags)))


def palette_obstruction():
    h = dict(enumerate(r.ring([0,1,2,3])+[(0,2),(1,3)]))
    mm = {4,5}
    factor,cs,q,types,paired = factor_data(h,mm,set())
    val,_ = good_flow(h,mm,cs,q,types,paired)
    multiplicities = [sum(4 in cycle for cycle in b)
                      for b,_ in b_covers(h,q,factor,cs,set(),set(),val)]
    assert multiplicities == [1]*6


def algebra():
    w=F(118,163)
    assert w*F(-1,6)+(1-w)*F(59,135)==0
    assert w*F(29,18)+(1-w)*F(212,135)==F(2347,1467)
    assert F(8,5)-F(2347,1467)==F(1,7335)
    assert F(212,135)-F(10,9)-F(1,45)==F(59,135)
    assert F(20,9)-F(212,135)==F(88,135)
    assert F(47,30)-F(1,4950) == F(14,9)+F(4,9)*F(27,1100) == F(3877,2475)
    assert F(1,40)-F(3,6600) == F(27,1100)
    assert F(1,20)-F(2,330)+F(2,6600) == F(73,1650)
    assert F(1,60)-F(4,330)-F(2,6600) == F(7,1650)
    assert F(118,163)/18+F(45,163)*F(88,135) == F(323,1467)
    for i in range(6):
        for x in range(6-i):
            for p in (F(0),F(1,6)):
                assert F(2,3)*(F(1,6)-p+p*(int(i>0)+F(x,5))) >= F(i+x,45)
    for t, expected, size in [(11,F(212,135),135),(16,F(47,30),180)]:
        a=3*12+22+t*14
        b=3*F(25,2)+F(41,2)+t*14
        assert a==b==expected*size
    for j in range(1,70):
        # If contraction ever uses the zero-free alternative, the prefixes
        # before this index obey the binary recurrence. Three surviving
        # thread labels also have a missing fourth translation.
        k=max(1,2**(j-1)-3) if j>=2 else 1
        for i in range(1,max(1,j-2)):
            assert 4*(2**(i-1)-1)+1 <= k
        assert j<=3 or 4*(2**(j-3)-1)+1==k
    assert F(19,270)*F(29,18)+F(1,6)*F(212,135)==(F(19,270)+F(1,6))*F(1823,1152)


if __name__ == '__main__':
    algebra()
    extra = [('Petersen with wheel hub',r.gp(5,2)+r.ring([0,10,11,12])+[(13,v) for v in (0,10,11,12)],{}),
             ('flower with digon hub',r.flower(5)+[(0,20),(0,20),(20,20)],{})]
    for item in [*r.fixtures(),r.crossover_fixture(),*extra,*planted(),cyclic_center_fixture()]:
        audit(*item)
        name,pairs,weights,*supplied=item
        weighted_witness(dict(enumerate(pairs)),weights,*supplied)
    for item in [cyclic_center_fixture(),next(planted()),*list(r.fixtures())[:12]]:
        cyclic_audit(dict(enumerate(item[1])))
    assert checks['tilt centers'] and checks['contracted matching edges'] and checks['paired blocks']
    weighted_witness(dict(enumerate(r.gp(5,2))),{e:3**(e+1) for e in range(15)})
    mixed_merge_audit()
    palette_obstruction()
    print(dict(checks))
