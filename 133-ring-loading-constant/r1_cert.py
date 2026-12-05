"""Exact finite certificate for the all-length bound in R1_PROOF.md (stdlib only)."""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

ONE = F(1)
ZERO = F(0)
TARGET = F(32, 25)


def grid(left, right, step):
    while left <= right:
        yield left
        left += step


def complement(intervals):
    """Closed cover of the complement in [0,1] of the closed good intervals."""
    seen = ZERO
    for low, high in sorted(intervals):
        low, high = max(low, ZERO), min(high, ONE)
        if low > high:
            continue
        if seen < low:
            yield seen, low
        seen = max(seen, high)
    if seen < ONE:
        yield seen, ONE


def covers(low, high, intervals):
    """Every real in [low, high] belongs to the union of the closed intervals."""
    for left, right in sorted(intervals):
        if left <= low <= right:
            if right >= high:
                return True
            low = right
    return False


def difference_sign(first, second, h):
    """Allowed signs of a-b for a,b in the intervals, conditioned on |a-b|>h."""
    negative = second[1] - first[0] > h
    positive = first[1] - second[0] > h
    if negative and positive:
        return None
    if negative:
        return 0
    if positive:
        return 1
    return IMPOSSIBLE


IMPOSSIBLE = 3  # genuine potential differences on an edge are -1, 0, or 1


def endpoint_certificate(diameter, midpoint, h, bound, spacing, box_width,
                         central_width, node_limit, anchor_offset=ZERO, audit=False):
    """Return a checked search-tree size, or None when this cover is inconclusive.

    Each actual last step will be compared separately to the two offsets used
    here. The selected greedy walks describe only the prefix.
    """
    offsets = (midpoint - diameter / 2, midpoint + diameter / 2)
    bands = [(2 - bound - z, bound - z) for z in offsets]
    splice_bands = [(lo + h, hi - h) for lo, hi in bands if lo + h <= hi - h]
    def nearest_error(s):
        return min(abs(s + z - 1) for z in offsets)

    def max_nearest_error(lo, hi):
        # Distance to two points is piecewise linear. Its only possible
        # interior local maximum is their midpoint.
        pivot = min(hi, max(lo, 1 - midpoint))
        return max(nearest_error(s) for s in (lo, hi, pivot))

    boxes = []
    domains = []
    anchors = list(grid(h / 2 + anchor_offset, 1 - h / 2, spacing))
    for anchor in anchors:
        assert h / 2 <= anchor <= 1 - h / 2
        gaps = list(complement((lo - anchor, hi - anchor) for lo, hi in bands))
        if audit:
            cuts = {ZERO, ONE}
            for low, high in bands:
                for point in (low, high):
                    cuts.add(max(ZERO, min(ONE, point - anchor)))
            for low, high in gaps:
                cuts.update((low, high))
            cuts = sorted(cuts)
            probes = cuts + [(a + b) / 2 for a, b in zip(cuts, cuts[1:])]
            assert all(nearest_error(anchor + f) <= bound - 1 or
                       any(a <= f <= b for a, b in gaps) for f in probes)
        if not gaps:
            if audit:
                assert max_nearest_error(anchor, anchor + 1) <= bound - 1
            return 0
        for forward in (True, False):
            domain = []
            for lo, hi in gaps:
                width = box_width
                if lo > 0 and hi < 1 and hi - lo <= central_width:
                    width = hi - lo
                while lo < hi:
                    right = min(hi, lo + width)
                    fixed, free = (anchor, anchor), (lo, right)
                    domain.append(len(boxes))
                    boxes.append((fixed, free) if forward else (free, fixed))
                    lo = right
            domains.append(tuple(domain))

    def splice_works(x, y):
        return covers(x[0] + y[0], x[1] + y[1], splice_bands)

    @lru_cache(maxsize=None)
    def edge(p, q):
        x, y = boxes[p]
        other_x, other_y = boxes[q]
        if not (splice_works(x, other_y) or splice_works(other_x, y)):
            return None
        before = difference_sign(x, other_x, h)
        after = difference_sign(y, other_y, h)
        if before == IMPOSSIBLE or after == IMPOSSIBLE:
            return IMPOSSIBLE
        if before is None or after is None:
            return None
        return after - before

    @lru_cache(maxsize=None)
    def audit_edge(p, q):
        x, y = boxes[p]
        u, v = boxes[q]
        error = min(max_nearest_error(x[0]+v[0], x[1]+v[1]),
                    max_nearest_error(u[0]+y[0], u[1]+y[1]))
        if 1 + h + error > bound:
            return None
        orders = []
        for a, b in ((x, u), (y, v)):
            orders.append([i for i in (0, 1) if
                           (b[1]-a[0] if i == 0 else a[1]-b[0]) > h])
        possibilities = {end-start for start in orders[0] for end in orders[1]}
        if not possibilities:
            return IMPOSSIBLE
        return possibilities.pop() if len(possibilities) == 1 else None

    def audit_conflict(components, p):
        # Reconstruct the entire graph and traverse it from scratch. This does
        # not use the incremental shifts or the interval-union implementation.
        labels = [q for component in components for q in component] + [p]
        graph = {q: [] for q in labels}
        for index, q in enumerate(labels):
            for r in labels[:index]:
                weight = audit_edge(q, r)
                if weight == IMPOSSIBLE:
                    return True
                if weight is not None:
                    graph[r].append((q, weight))
                    graph[q].append((r, -weight))
        values = {}
        for root in labels:
            if root in values:
                continue
            values[root] = 0
            stack = [root]
            while stack:
                q = stack.pop()
                for r, weight in graph[q]:
                    expected = values[q] + weight
                    if r not in values:
                        values[r] = expected
                        stack.append(r)
                    elif values[r] != expected:
                        return True
        return False

    def insert(components, p):
        # Each component maps a box ID to its potential, up to a common constant.
        merged = {p: 0}
        result = []
        for component in components:
            shift = None
            for q, value in component.items():
                diff = edge(q, p)
                if diff is None:
                    continue
                if diff == IMPOSSIBLE:
                    assert not audit or audit_conflict(components, p)
                    return None
                proposed = diff - value
                if shift is not None and shift != proposed:
                    assert not audit or audit_conflict(components, p)
                    return None
                shift = proposed
            if shift is None:
                result.append(component)
            else:
                merged.update((q, value + shift) for q, value in component.items())
        result.append(merged)
        return result

    class BudgetReached(Exception):
        pass

    visited = 0

    def excludes_all(remaining, components):
        nonlocal visited
        visited += 1
        if visited > node_limit:
            raise BudgetReached
        if not remaining:
            return False
        choices, *others = sorted(remaining, key=len)
        for p in choices:
            augmented = insert(components, p)
            if augmented is None:
                continue
            new_domains = []
            for domain in others:
                allowed = tuple(q for q in domain if insert(augmented, q) is not None)
                if not allowed:
                    break
                new_domains.append(allowed)
            else:
                if not excludes_all(new_domains, augmented):
                    return False
        return True

    try:
        if excludes_all(domains, []):
            return visited
        return None
    except BudgetReached:
        return None
    finally:
        edge.cache_clear()
        audit_edge.cache_clear()


def analytic_checks():
    # The small- and large-step (h,d) domains are triangles. All bounds below
    # are affine there, so their vertices certify the full domains.
    for h, d in ((ZERO, ZERO), (F(1,4), ZERO), (F(1,4), F(1,2))):
        assert d / 2 <= h
    for h, d in ((ZERO, ONE), (F(1,4), F(1,2)), (F(1,4), ONE)):
        assert (1+d)/2 - d == (1-d)/2 <= h
        assert d + h >= 1 - h
        assert 1 - (1-h) == h
    # Every identity in this loop is affine in the endpoint coordinates.
    for x, y in product((ZERO, ONE), repeat=2):
        s = x+y-1
        xb, yc = x-2*s/3, y-2*s/3
        assert xb == (2*(1-y)+x)/3 and yc == (2*(1-x)+y)/3
        assert 1-yc == (x+xb)/2 and 1-xb == (y+yc)/2
        assert (xb+y-1, x+yc-1, xb+yc-1) == (s/3, s/3, -s/3)
    # The piecewise-linear barrier can change slope only at these points.
    for s in (-ONE, -F(1,4), ZERO, F(1,4), ONE):
        assert abs(s) + min(abs(s-F(1,4)),abs(s+F(1,4))) >= F(1,4)
    xs = [F(i,25) for i in (5,11,17,8,14)]
    edges = list(zip(xs,xs[1:]+xs[:1]))
    assert sum(int(x<y)-int(x>y) for x,y in edges) == 1
    assert all(1+F(1,5)+abs(abs(x-y)-F(3,10)) == F(63,50) for x,y in edges)
    for x, y in ((F(1,10),F(7,20)),(F(9,20),F(7,10)),(F(7,10),F(9,20))):
        assert min((x-F(1,4), x+F(1,4)),key=lambda a:abs(2*a-1)) == y


def outer_checks(target):
    """Affine inequalities used in the two published outer cases."""
    left, right = 3 * target - F(7, 2), 3 - 2 * target
    assert 0 < left <= F(2, 5) <= right <= F(1, 2)
    assert F(7, 6) + left / 3 == target == (3 - right) / 2
    for delta in (ZERO, F(2, 5)):
        for d in (delta, 1-delta):
            for x in (ZERO, F(1,2)):
                y = (1+d)/2
                assert delta/4 <= y <= 1-delta/4
                assert abs(x+y-1) <= (1-delta)/2
                if d == delta:
                    xb, yc = (2*(1-y)+x)/3, (2*(1-x)+y)/3
                    assert (1-delta)/3 <= xb <= F(1,2)
                    assert F(1,2) <= yc <= (5+delta)/6
                for v in (ZERO, d):
                    assert abs(y-v-F(1,2)) <= d/2
        assert 1+delta/2 <= F(7,6)+delta/3
    for delta in (right, F(1,2)):
        for d, x in product((delta,1-delta),(ZERO,F(1,2))):
            assert 1 + abs(x+(1+d)/2-1) <= (3-delta)/2 <= target
    for delta in (ZERO, left):
        h = delta / 2
        assert (1 - delta) / 3 >= delta / 4
        assert (5 + delta) / 6 <= 1 - delta / 4
        assert h + (1 - delta) / 6 + 1 == F(7, 6) + delta / 3
        assert 1 + delta / 2 <= target
    return left, right


def cells(target):
    left, right = outer_checks(target)
    # A rectangle in (delta, midpoint) is reduced to its center with an
    # additive error of half the midpoint width plus one quarter the delta width.
    delta_step, mid_step = F(1, 100), F(1, 100)
    for lower in grid(left, right, delta_step):
        if lower == right:
            break
        upper = min(right, lower + delta_step)
        for small in (True, False):
            largest = upper if small else 1 - lower
            # Absolute midpoint. We represent the reflected instance with t <= 0.
            for lo in grid(ZERO, largest / 2, mid_step):
                if lo == largest / 2:
                    break
                hi = min(largest / 2, lo + mid_step)
                yield lower, upper, small, lo, hi


def certificate_data(cell, target):
    lower, upper, small, lo, hi = cell
    delta = (lower + upper) / 2
    diameter = delta if small else 1 - delta
    mid = (lo + hi) / 2
    error = (hi - lo) / 2 + (upper - lower) / 4
    for dd, tt, sign in product((lower, upper), (lo, hi), (-1, 1)):
        actual = dd if small else 1 - dd
        assert abs(-tt + sign * actual / 2 - (-mid + sign * diameter / 2)) <= error
    return diameter, mid, upper / 2, target - error


def certify_cell(cell, target=TARGET, depth=0, audit=False):
    diameter, midpoint, h, bound = certificate_data(cell, target)
    # Anchor grids in thousandths. Each is independently sufficient if it closes.
    for spacing, width, middle, offset in (
        (40, 40, 140, 0), (35, 40, 140, 0), (65, 70, 200, 7),
        (30, 40, 220, 15), (50, 40, 200, 16), (27, 75, 200, 0),
        (27, 75, 200, 20), (23, 75, 200, 0), (25, 30, 140, 0),
    ):
        result = endpoint_certificate(diameter, -midpoint, h, bound,
                                      F(spacing, 1000), F(width, 1000),
                                      F(middle, 1000), 450, F(offset, 1000))
        if result is not None:
            if audit:
                replay = endpoint_certificate(diameter, -midpoint, h, bound,
                                              F(spacing, 1000), F(width, 1000),
                                              F(middle, 1000), 450, F(offset, 1000), True)
                assert replay == result
            return [(result, cell)]
    if depth >= 6:
        raise AssertionError(f'Unresolved cell {cell}')
    lower, upper, small, lo, hi = cell
    if 2*(hi-lo) >= upper-lower:
        split = (lo+hi)/2
        children = [(lower, upper, small, lo, split), (lower, upper, small, split, hi)]
    else:
        split = (lower+upper)/2
        children = [(lower, split, small, lo, hi), (split, upper, small, lo, hi)]
    return [leaf for child in children for leaf in certify_cell(child, target, depth+1, audit)]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run the verifier without Python optimization flags.')
    analytic_checks()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--audit', action='store_true', help='rebuild every contradiction in each successful tree')
    audit = parser.parse_args().audit
    initial = list(cells(TARGET))
    leaves = [leaf for cell in initial for leaf in certify_cell(cell, audit=audit)]
    nodes = [n for n, _ in leaves]
    print(f'Certified C_95 <= {TARGET}; {len(initial)} initial rectangles; '
          f'{len(leaves)} certified rectangles; {sum(nodes)} search nodes; '
          f'largest tree {max(nodes)}.')
