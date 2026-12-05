"""Finite local proof for one or two removed blue legs in a one-red packing."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from r2_obstructions import edge, shapes, tipsets, triangle, valid


def one_shape(n):
    danger = triangle(0, 1, 2)
    outside = edge(0, 1)
    front = triangle(0, 2, 3)
    for spine in sorted(front - {edge(0, 2)}):
        legs = front - {spine}
        reds = {outside, spine}
        blues = legs | (danger - {outside})
        if not valid(reds, blues):
            continue
        for tips in tipsets(4, spine, n):
            spares = tuple(triangle(*spine, v) - {spine} for v in tips)
            used = blues.union(*spares)
            if not any(p & legs for p in spares) and valid(reds, used):
                yield spine, None, reds, used, front, spares, ()


def spare_tips(spine, spares):
    return frozenset(
        next(iter(set.union(*map(set, page)) - set(spine))) for page in spares
    )


def obstruction(shape, stats, protected=(), forced=None, extra_blue=(), no_joint=False):
    """Can actual disjoint books prevent packing every named red once?"""
    a, b, red, blue, front, left, right = shape
    blue = blue | set(extra_blue)
    if not valid(red, blue):
        return False
    danger = triangle(0, 1, 2)
    pool = (danger - red).union(*left, *right) - front
    fresh = 1 + max(max(e) for e in red | blue)
    frames = set()
    for i, j in combinations(sorted(pool), 2):
        for (u, x), (v, y) in product((i, i[::-1]), (j, j[::-1])):
            if x == y:
                continue
            if u == v:
                for w in set(range(fresh + 1)) - {u, x, y}:
                    frames.add((edge(u, w), edge(x, y)))
            elif len({u, v, x, y}) == 4:
                frames.add((edge(u, v), edge(x, y)))
    books = []
    for spine, tips in sorted(frames):
        if spine in red | blue:
            continue
        left_side, right_side = (triangle(*spine, z) - {spine} for z in tips)
        spokes = left_side | right_side
        if (spokes | {spine}) & front or spokes & red:
            continue
        if any(p & left_side and p & right_side for p in left + right):
            continue
        if not valid(red | {spine}, blue | spokes):
            continue
        if any(
            pair in (spine, tips) and all(edge(u, z) in spokes for z in pair)
            for u, pair in protected
        ):
            continue
        if no_joint:
            pair = protected[0][1]
            if pair in (spine, tips) and all(
                edge(u, z) in spokes for u in (3, 4) for z in pair
            ):
                continue
        label = fresh + len(books)

        def rename(e):
            return (e[0], label) if e[1] == fresh else e

        books.append(
            (
                rename(spine),
                frozenset(map(rename, left_side)),
                frozenset(map(rename, right_side)),
            )
        )

    def packing(reds, blues):
        vertices = set.union(*map(set, blues))
        groups = [
            sorted(
                (
                    triangle(*s, v) - {s}
                    for v in vertices
                    if edge(s[0], v) in blues and edge(s[1], v) in blues
                ),
                key=lambda page: tuple(sorted(page)),
            )
            for s in sorted(reds)
        ]
        groups.sort(key=len)

        def extend(i, used):
            if i == len(groups):
                return used
            for page in groups[i]:
                if not page & used:
                    answer = extend(i + 1, used | page)
                    if answer is not None:
                        return answer
            return None

        return extend(0, frozenset())

    @cache
    def visit(selected):
        stats["states"] += 1
        rs, bs, occupied = set(red), set(blue), set(front)
        for i in selected:
            sp, left_side, right_side = books[i]
            rs.add(sp)
            bs.update(left_side | right_side)
            occupied.update(left_side | right_side | {sp})
        aug = packing(rs, bs)
        if aug is None:
            return True
        for i, (sp, left_side, right_side) in enumerate(books):
            if (
                not (left_side & aug and right_side & aug)
                or (left_side | right_side | {sp}) & occupied
            ):
                continue
            if valid(rs | {sp}, bs | left_side | right_side) and visit(selected | {i}):
                return True
        return False

    if forced:
        spine, tips = forced
        spokes = {edge(u, v) for u in spine for v in tips}
        for i, (sp, left_side, right_side) in enumerate(books):
            if sp == spine and left_side | right_side == spokes:
                return visit(frozenset({i}))
        return False
    return visit(frozenset())


def main():
    stats = Counter()
    for n, m, expected in (
        (2, 0, (3, 1)),
        (3, 0, (3, 0)),
        (2, 2, (21, 4)),
        (2, 3, (22, 0)),
        (3, 3, (43, 0)),
    ):
        survivors = total = 0
        for shape in shapes(n, m) if m else one_shape(n):
            total += 1
            if not obstruction(shape, stats):
                continue
            survivors += 1
            a, b, _, _, _, left, right = shape
            tips = tuple(sorted(spare_tips(a, left)))
            (ua,) = set(a) & {0, 2}
            if not b:
                assert not obstruction(shape, stats, ((ua, tips),))
            else:
                assert tips == tuple(sorted(spare_tips(b, right)))
                (ub,) = set(b) & {1, 2}
                for bare, other in ((a, ub), (b, ua)):
                    protect = tuple((u, tips) for u in (*bare, other))
                    assert not obstruction(shape, stats, protect)
                remote = ((ua, tips), (ub, tips))
                assert not obstruction(shape, stats, remote, no_joint=True)
                assert not obstruction(shape, stats, remote, ((3, 4), tips))
                if (ua, ub) != (0, 1):
                    assert not obstruction(
                        shape, stats, remote, (tips, (3, 4)), ((3, 4),)
                    )
                    assert not valid(shape[2] | {(3, 4)}, shape[3])
        assert (total, survivors) == expected
        print("spare lists", (n, m), "shapes", total, "survivors", survivors)
    print("Exact blocker states", stats["states"])


if __name__ == "__main__":
    main()
