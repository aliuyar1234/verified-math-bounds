"""Semantic controls from a small greedy partition for the contact encodings."""
from itertools import combinations
from r2_sources import require, ideals
from r2_rejected import high_points, contacts


def paths(signs, vertices, rejected):
    incoming, outgoing, extended = {}, {}, {}
    four, ends, five, six = set(), set(), set(), set()
    for c in (1, -1):
        for length in range(2, 7):
            for chain in combinations(vertices, length):
                if not all(signs[chain[k:k+3]] == c for k in range(length-2)):
                    continue
                i, j, k = chain[0], chain[-2], chain[-1]
                incoming[c, j, k] = outgoing[c, i, chain[1]] = length-1
                if c == -1:
                    edge = i, chain[1]
                    extended[edge] = max(extended.get(edge, 0), length-1+(k in rejected))
                if length == 4:
                    four.add((c, i, j, k))
                    ends.add((c, i, k))
                if c == 1 and length == 5:
                    five.add((i, j, k))
                if c == 1 and length == 6:
                    six.add((i, k))
    return incoming, outgoing, extended, four, ends, five, six


def control(task, signs, size, ends_count):
    """The selected vertices remain in their ambient index order."""
    core = list(range(size))
    left = list(range(size, size+5))
    special = list(range(size+5, size+5+ends_count))
    right = list(range(special[-1]+1, special[-1]+6))
    ambient = list(range(right[-1]+1))
    rejected = set(core+special)
    full_in, full_out, *_ = paths(signs, ambient, rejected)
    a = special[0]
    high = [j for j in core if any(full_in[1, i, j] == 4 for i in range(j))]
    require(high, 'no high points')
    count = len(high)
    if task == 'H':
        arm = next(list(q) for q in combinations(range(high[0]), 4)
                   if all(signs[t] == 1 for t in combinations((*q, high[0]), 3)))
        owner = dict(enumerate(arm+high+left+special+right))
    else:
        owner = {}
        shapes = ideals(3, 3)
        for j in core:
            if j in high:
                continue
            t = tuple(max((full_in[-1, i, j] for i in range(j)
                           if full_in[1, i, j] >= r), default=0) for r in range(1, 4))
            owner[shapes.index(t)] = j
        if task == 'F':
            special = [a]
        for j, k in enumerate(high+left+special+right, len(shapes)):
            owner[j] = k
        require(len(owner) == size+10+len(special), 'duplicated contact shape')
    selected = sorted(owner.values())
    inc, out, extended, four, ends, five, six = paths(signs, selected, rejected)
    local = paths(signs, core+[a], rejected)[1]
    values = [None]
    actual = [t for t in combinations(core+[a], 6)
              if all(signs[q] == 1 for q in combinations(t, 3))]
    starts = set()
    if task == 'J':
        for t in combinations(core+[a+1], 6):
            if all(signs[q] == 1 for q in combinations(t, 3)):
                starts.add(t[0])

    def truth(lit):
        return values[abs(lit)] == (lit > 0)

    def evaluate(kind, args):
        if kind == 'true':
            return True
        if kind == 'occupied':
            return args[0] in owner
        if kind == 'both':
            return all(truth(t) for t in args)
        if kind == 'count':
            counter, i, k = args
            return sum(truth(t) for t in counter[1][:i+1]) >= k
        if kind == 'last':
            return owner.get(args[0]) == size-1
        if kind == 'turn':
            return (all(i in owner for i in args)
                    and signs[tuple(sorted(owner[i] for i in args))] == 1)
        if kind == 'role':
            r, i = args
            return any(t[r-1] == owner.get(i) for t in actual)
        if kind == 'span':
            return owner.get(args[0]) in starts
        if kind in ('pivot', 'down'):
            c = args.pop(0) if kind == 'pivot' else -1
            j, r, i = args
            if i not in owner or j not in owner:
                return False
            i, j = owner[i], owner[j]
            if kind == 'pivot':
                if i >= j or inc[c, i, j] < r:
                    return False
                return all(signs[min(h, i), max(h, i), j] != (c if h < i else -c)
                           for h in selected if h < j and h != i and inc[c, h, j] >= r)
            if i <= j or extended[j, i] < r:
                return False
            return all(signs[j, min(h, i), max(h, i)] == (1 if h > i else -1)
                       for h in selected if h > j and h != i and extended[j, h] >= r)
        if kind in ('incoming', 'outgoing', 'four', 'ends'):
            c = args.pop(0)
        if kind in ('incoming', 'outgoing', 'extended', 'local'):
            r = args.pop()
        if not all(i in owner for i in args):
            return False
        p = tuple(owner[i] for i in args)
        if p != tuple(sorted(p)):
            return False
        if kind in ('before', 'live'):
            return True
        if kind == 'incoming':
            array = full_in if task == 'H' and c == -1 else inc
            return array[(c, *p)] >= r
        if kind == 'outgoing':
            return full_out[(c, *p)] >= r
        if kind == 'extended':
            return extended[p] >= r
        if kind == 'local':
            return local[(1, *p)] >= r
        if kind == 'ends':
            return (c, *p) in ends
        if kind == 'four':
            return (c, *p) in four
        if kind == 'five':
            return p in five
        if kind == 'six':
            return p in six
        raise ValueError(f'unknown contact control variable {kind}')

    def assign(index, key):
        if index == len(values):
            values.append(evaluate(key[0], list(key[1:])))

    def test(index, clause):
        if not any(truth(x) for x in clause):
            raise ValueError(f'{task} control failed on clause {index}, {clause}')

    if task == 'H':
        gap = int(ends_count == 3)
        variables, total = high_points(count, ends_count-gap, bool(gap), test, assign, gap=gap)
    else:
        variables, total = contacts(task, size, count, test, assign)
    require(variables+1 == len(values), 'contact control dimensions')
    print(f'{task} control checked {total} clauses at {size} ordinary and {count} high points.',
          flush=True)
