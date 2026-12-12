"""Ambient five-cup ends in the rejected set, split at a first marked point."""
from itertools import combinations
from r2_sources import Formula, require


def layout(count, before, slot):
    require(1 <= before < count, 'number of earlier high points')
    require(slot is None or 0 <= slot < 4+before, 'extra predecessor')
    shift = lambda i: i+int(slot is not None and slot <= i)
    prefix = [shift(i) for i in range(4)]
    early = [shift(i) for i in range(4, 4+before)]
    left = range(early[-1]+1, early[-1]+6)
    later = range(left.stop, left.stop+count-before)
    right = range(later.stop, later.stop+5)
    return prefix, early, left, later, right


def contact(count, before, slot, use_pred, keep, valuation=None):
    f = Formula(keep, valuation)
    var, add, true = f.var, f.add, f.true
    prefix, early, left, later, right = layout(count, before, slot)
    a = later[0]
    high = [*early, *later]
    names = range(right.stop)
    retained = [*left, *right]
    turn = {t: var('turn', *t) for t in combinations(names, 3)}
    end = {i: (var('endpoint', i) if i in later[1:] else true if i == a else -true)
           for i in names}
    f.count_range([end[i] for i in later], 1, min(4, len(later)))
    for chain in ([*prefix, early[0]], [early[-1], *left], [later[-1], *right]):
        for t in combinations(chain, 3):
            add(turn[t])
    for i in names:
        if i > a:
            add(-turn[early[-1], a, i])
    inc, out, kept = {}, {}, {}
    limits = ((1, 6), (-1, 5))
    for i, j in combinations(names, 2):
        for c, limit in limits:
            for ranks, key in ((inc, 'incoming'), (out, 'outgoing')):
                ranks[c, i, j, 1] = true
                for d in range(2, limit+1):
                    x = ranks[c, i, j, d] = -true if d == limit else var(key, c, i, j, d)
                    add(-x, ranks[c, i, j, d-1])
            for d in range(2, limit):
                add(-inc[c, i, j, d], -out[c, i, j, limit+1-d])
        if i in high and j in high:
            add(end[j], -inc[1, i, j, 5])
        if j in high:
            add(-inc[-1, i, j, 4])
            add(out[-1, i, j, 2])
        if i in high:
            add(-end[i], -out[-1, i, j, 3])
            add(-end[i], inc[-1, i, j, 2])
            if j in high:
                add(end[j], inc[-1, i, j, 2])
                add(-out[-1, i, j, 4])
                if j+1 in high:
                    add(-end[i], -inc[1, i, j, 4])
        if i in retained and j in retained:
            for d in range(1, 6):
                x = kept[i, j, d] = (true if d == 1 else -true if d == 5
                                     else var('retained', i, j, d))
                if d >= 2:
                    add(-x, kept[i, j, d-1])
                    add(-x, inc[1, i, j, d])
    for j in later:
        add(-end[j], *(inc[1, i, j, 5] for i in high if i < j))
    if use_pred:
        pairs = []
        for j in early:
            for i in ([slot] if slot is not None else range(j)):
                if i < j:
                    p = var('predecessor', i, j)
                    pairs.append(p)
                    add(-p, turn[i, j, a])
                    add(-p, inc[1, i, j, 4])
                    add(-p, inc[1, j, a, 5])
        add(*pairs)
    for i, j in combinations(high, 2):
        for k in later:
            if k <= j:
                continue
            if k+1 in high:
                add(-end[i], -end[k], end[j])
                add(-end[j], -inc[1, i, k, 5], inc[1, i, j, 5])
                add(-end[i], -inc[1, j, k, 5])
            add(-end[i], -inc[1, i, j, 5])
    for i, j, k in combinations(names, 3):
        s = turn[i, j, k]
        for c, limit in limits:
            for d in range(1, limit):
                add(-c*s, -inc[c, i, j, d], inc[c, j, k, d+1])
                add(-c*s, -out[c, j, k, d], out[c, i, j, d+1])
                if d >= 2:
                    add(-c*s, -inc[c, i, j, d], inc[c, i, k, d])
                    add(c*s, -inc[c, i, k, d], inc[c, i, j, d])
                    add(-c*s, -out[c, j, k, d], out[c, i, k, d])
                    add(c*s, -out[c, i, k, d], out[c, j, k, d])
        if i in high and j in high and k in high:
            add(-end[i], s)
            add(-inc[1, i, k, 5], end[j], s)
        if i in retained and j in retained and k in retained:
            for d in range(1, 5):
                add(-s, -kept[i, j, d], kept[j, k, d+1])
        add(-var('six', i, k), s)
    for group in combinations(names, 4):
        i, j, k, l = group
        packet = [turn[t] for t in combinations(group, 3)]
        for p, q, r in combinations(packet, 3):
            add(-p, q, -r)
            add(p, -q, r)
        u, x = packet[0], packet[3]
        for c, _ in limits:
            add(-c*u, -c*x, var('ends', c, i, l))
            add(-c*u, -c*x, var('four', c, i, k, l))
            add(-var('four', c, i, j, k), -c*x, -var('ends', -c, i, l))
        add(-var('four', 1, i, j, k), -x, var('five', i, k, l))
        add(-var('five', i, j, k), -x, var('six', i, l))
    return len(f.symbols), f.count


def contact_case(index, keep):
    require(1 <= index <= 22, 'ambient index')
    return contact(13, index if index <= 12 else 6,
                  None if index <= 12 else index-13, index == 6 or index > 12, keep)
