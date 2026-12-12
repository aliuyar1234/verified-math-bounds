"""Fixed order tests with an initial cup and a final prescribed chain."""
from itertools import combinations
from r2_sources import Formula, require


def arms(task, count, keep, valuation=None):
    """I has through points. Y has high points followed by a cap starter."""
    require(task in ('I', 'Y'), 'unknown arms task')
    f = Formula(keep, valuation)
    var, add, true = f.var, f.add, f.true
    high = range(4, 4+count)
    last = high[-1]+int(task == 'Y')
    names = range(last+5)
    turn = {t: var('turn', *t) for t in combinations(names, 3)}
    for t in combinations(range(5), 3):
        add(turn[t])
    for t in combinations(range(last, last+5), 3):
        add(turn[t] if task == 'I' else -turn[t])
    inc, out = {}, {}
    for i, j in combinations(names, 2):
        for c in (1, -1):
            for ranks, key in ((inc, 'incoming'), (out, 'outgoing')):
                ranks[c, i, j, 1] = true
                ranks[c, i, j, 5] = -true
                for d in range(2, 5):
                    z = ranks[c, i, j, d] = var(key, c, i, j, d)
                    add(-z, ranks[c, i, j, d-1])
            for d in range(2, 5):
                add(-inc[c, i, j, d], -out[c, i, j, 6-d])
        if i in high:
            add(inc[-1, i, j, 2])
        if task == 'I' and j in high:
            add(out[-1, i, j, 2])
        if task == 'Y' and j <= last:
            add(-inc[-1, i, j, 4])
            if j == last:
                add(out[1, i, j, 2])
    for i, j, k in combinations(names, 3):
        u = turn[i, j, k]
        for c in (1, -1):
            for d in range(1, 5):
                add(-c*u, -inc[c, i, j, d], inc[c, j, k, d+1])
                add(-c*u, -out[c, j, k, d], out[c, i, j, d+1])
    for group in combinations(names, 4):
        i, j, k, l = group
        packet = [turn[t] for t in combinations(group, 3)]
        for a, b, d in combinations(packet, 3):
            add(-a, b, -d)
            add(a, -b, d)
        u, x = packet[0], packet[3]
        if i in high and j in high and k in high and l <= last:
            add(u, x)
        for c in (1, -1):
            add(-c*u, -c*x, var('ends', c, i, l))
            add(-c*u, -c*x, var('four', c, i, k, l))
            add(-var('four', c, i, j, k), -c*x, -var('ends', -c, i, l))
    return len(f.symbols), f.count
