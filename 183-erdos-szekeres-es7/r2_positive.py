"""Positive controls for the encoding, independent of RUP replay.

Build the semantic assignment from integer points or an abstract sign table. Check every
generated clause with the count set to the number of core vertices present.
"""
from itertools import combinations

from r2_sources import generate, ideals, require


def positive(task, points, core_size):
    n = len(points)
    signs = {}
    for i, j, k in combinations(range(n), 3):
        (u, a), (v, b), (w, c) = (points[t] for t in (i, j, k))
        det = (v-u)*(c-b) - (w-v)*(b-a)
        require(u < v < w and det != 0, 'bad positive example')
        signs[i, j, k] = 1 if det > 0 else -1

    positive_signs(task, n, signs, core_size, "integer")


def positive_signs(task, n, signs, core_size, kind="abstract"):
    mixed = task == 'D'
    # Enumerate actual chains by point indices, independent of the CNF.
    incoming, outgoing = {}, {}
    four, ends, five, six = set(), set(), set(), set()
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

                if c == 1 and length == 5:
                    five.add((i, j, k))
                if c == 1 and length == 6:
                    six.add((i, k))

    def vertical(i, j):
        if mixed:
            return 4 - outgoing[-1, i, j]
        return incoming[-1, i, j]

    shapes = ideals(4, 3) if not mixed else [t for t in ideals(5, 3) if t[-1] != 1]
    owner = {}
    for j in range(core_size):
        shape = tuple(max((vertical(i, j) for i in range(j)
                           if incoming[1, i, j] >= r), default=0) for r in range(1, len(shapes[0])+1))
        owner[shapes.index(shape)] = j
    require(len(owner) == core_size, 'repeated positive state')
    for j in range(core_size, n):
        owner[len(shapes) + j-core_size] = j

    def interprets(kind, key):
        if kind == 'true':
            return True
        if kind == 'occupied':
            return key[0] in owner
        if kind == 'count':
            counter, i, k = key
            return sum(values[j] for j in counter[1][:i+1]) >= k
        if kind == 'both':
            return all(values[abs(t)] == (t > 0) for t in key)
        if kind in ('start', 'second', 'penultimate'):
            if key[0] not in owner:
                return False
            v = owner[key[0]]
            if kind == 'start':
                return any(outgoing[1, v, j] == 5 for j in range(v+1, n))
            if kind == 'second':
                return any(outgoing[1, i, v] == 5 for i in range(v))
            return any(incoming[1, v, j] == 5 for j in range(v+1, n-1))
        if kind == 'last':
            return owner.get(key[0]) == core_size-1
        if kind == 'chronological cup':
            if not all(i in owner for i in key):
                return False
            return signs[tuple(sorted(owner[i] for i in key))] > 0
        if kind in ('incoming', 'outgoing', 'predecessor', 'successor', 'ends', 'four'):
            c = key.pop(0)
        if kind in ('incoming', 'outgoing', 'predecessor', 'successor'):
            r = key.pop()
        if kind == 'label':
            y, x = key.pop(), key.pop()
        if not all(i in owner for i in key):
            return False
        p = tuple(owner[i] for i in key)
        if p != tuple(sorted(p)):
            return False
        if kind in ('before', 'live'):
            return True
        if kind == 'incoming':
            return (vertical(*p) if c == -1 else incoming[(c, *p)]) >= r
        if kind == 'outgoing':
            return outgoing[(c, *p)] >= r
        if kind == 'label':
            return (incoming[(1, *p)], vertical(*p)) == (x, y)
        if kind == 'predecessor':
            return signs[p] == c and incoming[c, p[0], p[1]] >= r
        if kind == 'successor':
            return signs[p] == c and outgoing[c, p[1], p[2]] >= r
        if kind == 'four':
            return (c, *p) in four
        if kind == 'ends':
            return (c, *p) in ends
        if kind == 'five':
            return p in five
        if kind == 'six':
            return p in six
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

    count, total = generate(task, core_size, test, assign)
    require(len(values) == count+1, 'positive valuation size')
    print(f'{task} {kind} positive control passed on all {total} clauses at core size {core_size}.',
          flush=True)
