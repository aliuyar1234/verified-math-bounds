"""Positive controls for the encoding, independent of RUP replay.

Build the semantic assignment from integer points or an abstract sign table. Check every
generated clause with the count set to the number of core vertices present.
"""
from itertools import combinations

from r2_sources import ideals, require
from r2_balance import balance


def positive(task, points, core_size, **extra):
    n = len(points)
    signs = {}
    for i, j, k in combinations(range(n), 3):
        (u, a), (v, b), (w, c) = (points[t] for t in (i, j, k))
        det = (v-u)*(c-b) - (w-v)*(b-a)
        require(u < v < w and det != 0, 'bad positive example')
        signs[i, j, k] = 1 if det > 0 else -1

    positive_signs(task, n, signs, core_size, "integer", **extra)


def positive_signs(task, n, signs, core_size, kind="abstract", markers=()):
    prefix = core_size + len(markers)
    core = [i for i in range(prefix) if i not in markers]
    require(len(core) == core_size, 'incorrect markers')
    # Enumerate actual chains by point indices, independent of the CNF.
    incoming, outgoing = {}, {}
    four, ends = set(), set()
    for c in (1, -1):
        for i, j in combinations(range(n), 2):
            incoming[c, i, j] = outgoing[c, i, j] = 1
        for length in range(3, 7):
            for q in combinations(range(n), length):
                if any(signs[q[k:k+3]] != c for k in range(length-2)):
                    continue
                i, j, k = q[0], q[-2], q[-1]
                incoming[c, j, k] = length-1
                outgoing[c, i, q[1]] = length-1
                if length == 4:
                    four.add((c, i, j, k))
                    ends.add((c, i, k))


    shapes = ideals(3, 3)
    owner = {}
    high = []
    for j in core:
        if any(incoming[1, i, j] == 4 for i in range(j)):
            high.append(j)
            continue
        shape = tuple(max((incoming[-1, i, j] for i in range(j)
                           if incoming[1, i, j] >= r), default=0) for r in range(1, 4))
        owner[shapes.index(shape)] = j
    require(len(owner)+len(high) == core_size, 'repeated positive state')
    for i, j in enumerate((*high, *markers, *range(prefix, n))):
        owner[len(shapes)+i] = j

    def semantic(literal):
        return values[abs(literal)] == (literal > 0)

    def interprets(kind, key):
        if kind == 'both':
            return all(semantic(x) for x in key)
        if kind in ('direct', 'ends cap'):
            j = owner[key[0]]
            return any(incoming[-1, i, j] == 4 for i in range(j)
                       if kind == 'ends cap' or i in core)
        if kind == 'extreme':
            c, j, r, i = key
            if i not in owner or j not in owner:
                return False
            i, j = owner[i], owner[j]
            # Among edges with enough rank, keep the smallest incoming
            # slope for a cup, the largest for a cap. For h<i<j the
            # slope of ij exceeds that of hj exactly on a cup turn.
            if i >= j or incoming[c, i, j] < r:
                return False
            return all(signs[min(h, i), max(h, i), j] != (c if h < i else -c)
                       for h in range(j) if h != i and incoming[c, h, j] >= r)
        if kind == 'outgoing cup':
            i, j, r = key
            return (i in owner and j in owner and owner[i] < owner[j] and
                    outgoing[1, owner[i], owner[j]] >= r)
        if kind == 'true':
            return True
        if kind == 'occupied':
            return key[0] in owner
        if kind == 'count':
            counter, i, k = key
            return sum(values[abs(j)] == (j > 0) for j in counter[1][:i+1]) >= k
        if kind == 'last':
            return owner.get(key[0]) == prefix-1
        if kind == 'chronological cup':
            if not all(i in owner for i in key):
                return False
            return signs[tuple(sorted(owner[i] for i in key))] > 0
        if kind in ('incoming', 'ends', 'four'):
            c = key.pop(0)
        if kind == 'incoming':
            r = key.pop()
        if not all(i in owner for i in key):
            return False
        p = tuple(owner[i] for i in key)
        if p != tuple(sorted(p)):
            return False
        if kind in ('before', 'live'):
            return True
        if kind == 'incoming':
            return incoming[(c, *p)] >= r
        if kind == 'four':
            return (c, *p) in four
        if kind == 'ends':
            return (c, *p) in ends
        raise ValueError('unknown positive-control symbol')

    values = [None]

    def assign(index, key):
        if index == len(values):
            values.append(interprets(key[0], list(key[1:])))

    def test(index, clause):
        for lit in clause:
            if values[abs(lit)] == (lit > 0):
                return
        raise ValueError(f'example fails on {task} clause {index}, {clause}')

    count, total = balance(task, core_size, len(high), test, assign, tail_size=n-prefix)
    require(len(values) == count+1, 'positive valuation size')
    print(f'{task} {kind} control passed on all {total} clauses with {core_size} core points '
          f'and {len(high)} high points.', flush=True)


def controls(example, witness):
    p = example(3, 6)
    first = p[:14]+p[15:]
    witness(first, 5, 5)
    positive('M', first, 21, markers=(4, 8, 11, 13))
    later = sorted((10000*(y-80000000000*x)+x, -x) for x, y in p)[:28]
    witness(later, 5, 5)
    positive('L', later, 17)
