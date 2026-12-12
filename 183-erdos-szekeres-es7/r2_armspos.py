"""Small integer controls for the fixed order tests."""
from itertools import combinations
from r2_sources import require
from r2_armpair import arms


def control(task, points, orient):
    vertices = range(len(points))
    sign = {t: 1 if orient(*(points[i] for i in t)) > 0 else -1
            for t in combinations(vertices, 3)}
    inc, out, four, ends = {}, {}, set(), set()
    for c in (1, -1):
        for length in range(2, 6):
            for chain in combinations(vertices, length):
                if not all(sign[t] == c for t in combinations(chain, 3)):
                    continue
                i, j, k = chain[0], chain[-2], chain[-1]
                inc[c, j, k] = out[c, i, chain[1]] = length-1
                if length == 4:
                    four.add((c, i, j, k))
                    ends.add((c, i, k))
    values = [None]

    def assign(index, key):
        if index != len(values):
            return
        kind, *args = key
        if kind == 'true':
            val = True
        elif kind == 'turn':
            val = sign[tuple(args)] == 1
        elif kind in ('incoming', 'outgoing'):
            ranks = inc if kind == 'incoming' else out
            val = ranks[tuple(args[:3])] >= args[3]
        elif kind in ('four', 'ends'):
            val = tuple(args) in (four if kind == 'four' else ends)
        else:
            raise ValueError('unknown arm symbol')
        values.append(val)

    def test(index, clause):
        require(any(values[abs(t)] == (t > 0) for t in clause),
                f'failed arm valuation on {task} clause {index}')

    n, m = arms(task, 1, test, assign)
    require(n+1 == len(values), 'arm control dimensions')
    print(f'{task} integer control checked all {m} clauses.', flush=True)


def controls(example, witness, orient):
    p = example(3, 6)
    through = [p[i] for i in (0, 1, 5, 15, 25, 26, 27, 28, 29)]
    reverse = [(-x, y) for x, y in reversed(p)]
    last = [reverse[i] for i in (0, 1, 2, 3, 4, 15, 16, 18, 21, 25)]
    for task, points in (('I', through), ('Y', last)):
        control(task, points, orient)
    return reverse[:16]+last[-4:]
