"""Value all variables in a smaller ambient cap/cup instance by direct enumeration."""
from itertools import combinations
from r2_cross import ambient
from r2_crossmid import contact
from r2_sources import require


def cross_control(signs, rejected, middle=False, extra=None):
    whole = list(range(rejected[-1]+6))
    inc, out = {}, {}
    for c in (1, -1):
        for r in range(2, 7):
            for chain in combinations(whole, r):
                if all(signs[chain[k:k+3]] == c for k in range(r-2)):
                    inc[c, chain[-2], chain[-1]] = out[c, chain[0], chain[1]] = r-1
    high = [j for j in rejected if any(inc[1, i, j] >= 4 for i in range(j))]
    require(high[-1] == rejected[-1], 'cross control must include last high')
    first = next(list(p) for p in combinations(range(high[0]), 4)
                 if all(signs[t] == 1 for t in combinations((*p, high[0]), 3)))
    if middle:
        marked = [j for j in high if any(inc[1, i, j] == 5 for i in rejected if i < j)]
        a = marked[0]
        before = high.index(a)
        left = list(range(high[before-1]+1, high[before-1]+6))
        retained = left+whole[-5:]
        require(left[-1] < a and set(retained).isdisjoint(rejected), 'control block order')
        owners = sorted(first+high+retained+([] if extra is None else [extra]))
        require(len(owners) == len(set(owners)), 'distinct control names')
        slot = None if extra is None else owners.index(extra)
        kept = {}
        for length in range(2, 6):
            for chain in combinations(retained, length):
                if all(signs[t] == 1 for t in combinations(chain, 3)):
                    kept[chain[-2:]] = length-1
    else:
        owners = first + high + whole[-5:]
    four, ends, five, six = set(), set(), set(), set()
    for c in (1, -1):
        for size in (4, 5, 6):
            for chain in combinations(owners, size):
                if not all(signs[t] == c for t in combinations(chain, 3)):
                    continue
                i, j, k = chain[0], chain[-2], chain[-1]
                if size == 4:
                    four.add((c, i, j, k))
                    ends.add((c, i, k))
                if size == 5 and c == 1:
                    five.add((i, j, k))
                if size == 6 and c == 1:
                    six.add((i, k))
    values = [None]

    def truth(lit):
        return values[abs(lit)] == (lit > 0)

    def evaluate(kind, args):
        if kind == 'true':
            return True
        if kind == 'count':
            counter, i, k = args
            return sum(truth(t) for t in counter[1][:i+1]) >= k
        if kind in ('incoming', 'outgoing', 'four', 'ends'):
            c = args.pop(0)
        if kind in ('incoming', 'outgoing', 'retained'):
            r = args.pop()
        p = tuple(owners[i] for i in args)
        if kind == 'turn':
            return signs[p] == 1
        if kind == 'endpoint':
            return any(inc[1, i, p[0]] == 5 for i in rejected if i < p[0])
        if kind in ('incoming', 'outgoing'):
            return (inc if kind == 'incoming' else out)[(c, *p)] >= r
        if kind == 'retained':
            return kept[p] >= r
        if kind == 'predecessor':
            i, j = p
            return inc[1, i, j] == 4 and signs[i, j, a] == 1 and inc[1, j, a] == 5
        if kind == 'ends':
            return (c, *p) in ends
        if kind == 'four':
            return (c, *p) in four
        if kind == 'five':
            return p in five
        if kind == 'six':
            return p in six
        raise ValueError(f'unknown cross variable {kind}')

    def assign(index, key):
        if index == len(values):
            values.append(evaluate(key[0], list(key[1:])))

    def test(index, clause):
        require(any(truth(t) for t in clause), f'cross control, clause {index}')

    if middle:
        variables, total = contact(len(high), before, slot, True, test, assign)
    else:
        variables, total = ambient(len(high), test, assign)
    require(len(values) == variables+1, 'cross control dimensions')
    label = 'N' if middle else 'Q'
    print(f'{label} control checked {total} clauses with {len(high)} ambient high points.', flush=True)
