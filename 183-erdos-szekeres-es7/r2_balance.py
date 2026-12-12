"""Finite tests for additional points around a terminal restricted core.

The core uses a three by three list of low shapes and a fixed
number of high vertices in their true order.
"""
from itertools import combinations, permutations
from r2_sources import Formula, ideals, linear_orders, require


def balance(task, size, count, keep, valuation=None, tail_size=12):
    require(task in ('M', 'L', 'S'), 'unknown balance family')
    f = Formula(keep, valuation)
    var, add, true = f.var, f.add, f.true
    shapes = ideals(3, 3)
    low = range(len(shapes))
    high = range(low.stop, low.stop+count)
    shapes += [(3, 3, 3, 3)]*count
    m = high.stop
    core = range(m)
    late = task == 'L'
    mark = range(m, m+4 if task == 'M' else m)
    prefix = range(mark.stop)
    tail = range(mark.stop, mark.stop + (tail_size if late else 4))
    names = range(tail.stop)

    def both(x, y):
        if x == true or y == -true:
            return y
        if y == true or x == -true:
            return x
        z = var('both', x, y)
        add(-z, x)
        add(-z, y)
        add(-x, -y, z)
        return z

    def maximum(i, c):
        if i not in core:
            return 4
        return sum(h > 0 for h in shapes[i]) if c == 1 else shapes[i][0]

    def domain(i, j):
        dest = shapes[j] if j in core else (4,)*4
        for x, height in enumerate(dest, 1):
            for y in range(1, height+1):
                if i in low:
                    if x < 4 and y <= shapes[i][x-1]:
                        continue
                    if x > maximum(i, 1)+1 or y > maximum(i, -1)+1:
                        continue
                if i in high and y == 1:
                    continue
                if i in mark:
                    if x < 2:
                        continue
                    if j in mark and y < i-m+1:
                        continue
                yield x, y

    active = [var('occupied', i) if i in low else true for i in names]
    add(active[0])
    add(active[1])
    add(active[2], active[3])
    f.count_range(active[:low.stop], size-count, size-count)
    before, live, allowed = {}, {}, {}
    for i, j in combinations(names, 2):
        fixed = (j in tail or i in mark or
                 (j in low and all(a <= b for a, b in zip(shapes[i], shapes[j]))) or
                 (j in high and (i in high or maximum(i, -1) < 2)) or
                 (j in mark and maximum(i, 1) < 2))
        o = true if fixed else var('before', i, j)
        before[i, j], before[j, i] = o, -o
        for a, b in ((i, j), (j, i)):
            order = before[a, b]
            if order == -true:
                live[a, b] = -true
                allowed[a, b] = []
                continue
            g = live[a, b] = var('live', a, b)
            add(-g, active[a])
            add(-g, active[b])
            add(-g, order)
            add(-active[a], -active[b], -order, g)
            allowed[a, b] = list(domain(a, b))
            if not allowed[a, b]:
                add(-g)

    sign, triples = {}, []
    for group in combinations(names, 3):
        turn = var('chronological cup', *group)
        for i, j, k in permutations(group):
            sign[i, j, k] = turn
            if live[i, j] == -true or live[j, k] == -true:
                continue
            add(-live[i, j], -live[j, k], live[i, k])
            if live[i, k] != -true:
                triples.append((i, j, k))
    for t in combinations(mark, 3):
        add(-sign[t])
    if not late:
        for t in combinations(tail, 3):
            add(-sign[t] if task == 'S' else sign[t])
    for i in core:
        last = var('last', i)
        add(-last, active[i])
        for j in mark:
            add(-last, live[j, i])
        for j in core:
            if j != i:
                add(-last, -live[i, j])
        if not late:
            for j, k in combinations(tail, 2):
                add(-last, -sign[i, j, k] if task == 'S' else sign[i, j, k])
    add(*(var('last', i) for i in core))

    inc, support = {}, {}

    def corners(j):
        s = shapes[j]
        return [(x+1, h) for x, h in enumerate(s) if h > (s+(0,))[x+1]]

    for (i, j), g in live.items():
        cells = allowed[i, j]
        for c in (1, -1):
            vals = {p[0 if c > 0 else 1] for p in cells}
            inc[c, i, j, 5] = -true
            for r in range(4, 0, -1):
                above = inc[c, i, j, r+1]
                if not vals or r > max(vals):
                    u = -true
                elif r <= min(vals):
                    u = g
                elif r not in vals:
                    u = above
                else:
                    u = var('incoming', c, i, j, r)
                inc[c, i, j, r] = u
                if u != above:
                    add(-above, u)
        if g == -true or not cells:
            continue
        for x in sorted({p[0] for p in cells}):
            col = [y for a, y in cells if a == x]
            add(-inc[1, i, j, x], inc[1, i, j, x+1], inc[-1, i, j, min(col)])
            add(-inc[1, i, j, x], inc[1, i, j, x+1], -inc[-1, i, j, max(col)+1])
        if j in low:
            for x, y in corners(j):
                if (x, y) in cells:
                    flag = both(inc[1, i, j, x], inc[-1, i, j, y])
                    support.setdefault((j, x, y), []).append(flag)
    for i in low:
        for x, y in corners(i):
            add(-active[i], *support.get((i, x, y), ()))

    for i in high:
        add(*(inc[1, j, i, 4] for j in prefix if i != j))

    direct = {}
    if mark:
        for i in mark:
            z = direct[i] = var('direct', i)
            f.equivalent_or(z, (inc[-1, j, i, 4] for j in core))
            if size == 23:
                add(z)
        if size == 22:
            for i, j in combinations(mark, 2):
                add(direct[i], direct[j], inc[-1, i, j, 4])
    if late:
        out = {}
        for (i, j), g in live.items():
            if j not in tail:
                continue
            out[i, j, 1] = g
            for r in range(2, 6):
                missing = (r == 5 or g == -true or (r == 4 and i in tail) or j+r > len(names))
                u = out[i, j, r] = -true if missing else var('outgoing cup', i, j, r)
                add(-u, out[i, j, r-1])
                add(-u, -inc[1, i, j, 6-r])
        for i in core:
            add(-var('last', i), *(out[i, j, 4] for j in tail))
        for (i, j), g in live.items():
            if j not in tail or g == -true:
                continue
            for r in range(2, 5):
                if out[i, j, r] != -true:
                    add(-out[i, j, r], *(both(out[j, k, r-1], sign[i, j, k]) for k in tail if j < k))
        highs = []
        for i in tail:
            y = direct[i] = var('direct', i)
            f.equivalent_or(y, (inc[-1, j, i, 4] for j in core))
            z = var('ends cap', i)
            highs.append(z)
            f.equivalent_or(z, [y] + [inc[-1, j, i, 4] for j in tail if j < i])
            for j in tail:
                if i < j:
                    add(-z, inc[1, i, j, 2])
        f.count_range(highs, max(0, len(tail)+size-25))
        for t in combinations(tail, 26-size):
            add(*(direct[i] for i in t), *(inc[-1, i, j, 4] for i, j in combinations(t, 2)))

    if count == size-20:
        for i in low:
            add(-var('last', i))

    # At a given vertex and level a single extremal predecessor works
    # for every next vertex where the threshold is attained.
    for j in names:
        for c in (1, -1):
            for r in range(1, min(3, maximum(j, c))+1):
                following = [k for k in names if k != j and inc[c, j, k, r+1] != -true]
                if not following:
                    continue
                feasible = []
                for i in prefix if j in prefix else names:
                    if i == j or inc[c, i, j, r] == -true:
                        continue
                    z = var('extreme', c, j, r, i)
                    feasible.append(z)
                    add(-z, inc[c, i, j, r])
                    for k in following:
                        if i != k and live[i, k] != -true:
                            add(-z, -inc[c, j, k, r+1], c*sign[i, j, k])
                if j in low or (j in high and c == 1):
                    add(-active[j], *feasible)
                else:
                    for k in following:
                        add(-inc[c, j, k, r+1], *feasible)
    for i, j, k in triples:
        for c in (1, -1):
            t = c*sign[i, j, k]
            for r in range(1, 5):
                x = inc[c, i, j, r]
                add(-x, -live[j, k], -t, inc[c, j, k, r+1])
                if r > 1:
                    add(-x, -live[j, k], -t, inc[c, i, k, r])
                    add(-inc[c, i, k, r], -live[i, j], -live[j, k], t, x)
        if late and j in tail:
            for r in range(1, 4):
                add(-out[j, k, r], -live[i, j], -sign[i, j, k], out[i, j, r+1])

    path, endpoints = {}, {}
    for i, j, k in triples:
        for c in (1, -1):
            if inc[c, j, k, 3] == -true or maximum(j, c) < 2:
                continue
            u = path[c, i, j, k] = var('four', c, i, j, k)
            add(-u, live[i, j])
            add(-u, inc[c, j, k, 3])
            add(-u, c*sign[i, j, k])
            v = endpoints[c, i, k] = var('ends', c, i, k)
            add(-u, v)
    for group in combinations(names, 4):
        for i, j, k, l in linear_orders(group, before, -true):
            a, b, d = -live[i, j], -live[j, k], -live[k, l]
            first, second, third, last = (sign[t] for t in combinations((i, j, k, l), 3))
            for x, y, z in ((first, second, last), (second, third, last)):
                add(a, b, d, -x, y, -z)
                add(a, b, d, x, -y, z)
            for c in (1, -1):
                if (c, i, k, l) in path and inc[c, j, k, 2] != -true:
                    add(a, b, d, -c*first, -c*last, path[c, i, k, l])
                if (inc[c, k, l, 4] != -true and (c, i, j, k) in path and
                        (-c, i, l) in endpoints):
                    add(-path[c, i, j, k], d, -c*last, -endpoints[-c, i, l])
    return len(f.symbols), f.count
