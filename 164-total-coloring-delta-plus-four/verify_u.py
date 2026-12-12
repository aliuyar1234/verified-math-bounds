#!/usr/bin/env python3
"""Theorem U. Run the six finite regression groups with python3 -B verify_u.py."""
import itertools as it
from collections import Counter, deque
from math import comb, factorial
from functools import lru_cache

if not __debug__:
    raise SystemExit("Checks require assertions. Run without -O.")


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
