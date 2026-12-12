"""Bound the rejected vertices that end a five-cup anywhere in the ambient set."""
from itertools import combinations
from r2_sources import Formula


def ambient(count, keep, valuation=None):
    """The first high points in the rejected set, four witnesses and a retained cup."""
    f = Formula(keep, valuation)
    var, add, true = f.var, f.add, f.true
    high = range(4, count+4)
    retained = range(high.stop, high.stop+5)
    names = range(retained.stop)
    core = range(high.stop)
    signs = {t: var('turn', *t) for t in combinations(names, 3)}
    end = [var('endpoint', i) if i in high else -true for i in names]
    add(-end[4])
    f.count_range([end[i] for i in high], 0, min(4, count))
    for seq in (range(5), [high[-1], *retained]):
        for triple in combinations(seq, 3):
            add(signs[triple])

    inc, out = {}, {}
    for i, j in combinations(names, 2):
        for c, limit in ((1, 6), (-1, 5)):
            for ranks, key in ((inc, 'incoming'), (out, 'outgoing')):
                ranks[c, i, j, 1] = true
                for r in range(2, limit+1):
                    x = ranks[c, i, j, r] = -true if r == limit else var(key, c, i, j, r)
                    add(-x, ranks[c, i, j, r-1])
            for r in range(2, limit):
                add(-inc[c, i, j, r], -out[c, i, j, limit+1-r])
        if j in high:
            if i in high:
                add(end[j], -inc[1, i, j, 5])
            add(-inc[-1, i, j, 4])
            add(out[-1, i, j, 2])
        if i in high:
            add(-end[i], -out[-1, i, j, 3])
            add(-end[i], inc[-1, i, j, 2])
            if j in core:
                add(end[j], inc[-1, i, j, 2])
                add(-out[-1, i, j, 4])
                if j+1 in core:
                    add(-end[i], -inc[1, i, j, 4])
    for j in high:
        add(-end[j], *(inc[1, i, j, 5] for i in high if i < j))
    for i, j, k in combinations(high, 3):
        if k+1 in core:
            add(-end[i], -end[k], end[j])
            add(-end[j], -inc[1, i, k, 5], inc[1, i, j, 5])
    for i, j, k in combinations(high, 3):
        if k+1 in core:
            add(-end[i], -inc[1, j, k, 5])
        if j+1 in core:
            add(-end[i], -inc[1, i, j, 5])
    for i, j, k in combinations(names, 3):
        turn = signs[i, j, k]
        for c, limit in ((1, 6), (-1, 5)):
            for r in range(1, limit):
                add(-c*turn, -inc[c, i, j, r], inc[c, j, k, r+1])
                add(-c*turn, -out[c, j, k, r], out[c, i, j, r+1])
                if r >= 2:
                    add(-c*turn, -inc[c, i, j, r], inc[c, i, k, r])
                    add(c*turn, -inc[c, i, k, r], inc[c, i, j, r])
                    add(-c*turn, -out[c, j, k, r], out[c, i, k, r])
                    add(c*turn, -out[c, i, k, r], out[c, j, k, r])
        if i in high and k in core:
            add(-end[i], turn)
            add(-inc[1, i, k, 5], end[j], turn)
        add(-var('six', i, k), turn)
    for group in combinations(names, 4):
        i, j, k, l = group
        packet = [signs[t] for t in combinations(group, 3)]
        for a, b, d in combinations(packet, 3):
            add(-a, b, -d)
            add(a, -b, d)
        u, x = packet[0], packet[3]
        for c in (1, -1):
            add(-c*u, -c*x, var('ends', c, i, l))
            add(-c*u, -c*x, var('four', c, i, k, l))
            add(-var('four', c, i, j, k), -c*x, -var('ends', -c, i, l))
        add(-var('four', 1, i, j, k), -x, var('five', i, k, l))
        add(-var('five', i, j, k), -x, var('six', i, l))
    return len(f.symbols), f.count


