"""Finite all-blue obstruction proof for clean three-spare singles in Round 5."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from r2_obstructions import edge, tipsets, triangle, valid


def shapes5(s, t):
    z = triangle(0, 1, 2)
    front = triangle(0, 2, 3)
    back = triangle(1, 2, 4) if t else frozenset()
    for a, b in product(
        sorted(front - {edge(0, 2)}), sorted(back - {edge(1, 2)}) if t else [None]
    ):
        red = {a} | ({b} if t else set())
        W = (front - {a}) | (back - {b})
        base = 5 if t else 4
        blue = W | (z - red)
        if not valid(red, blue):
            continue
        for A in tipsets(base, a, s):
            left = tuple(triangle(*a, v) - {a} for v in A)
            bb = blue.union(*left)
            if any(p & W for p in left) or not valid(red, bb):
                continue
            for B in tipsets(max(base, max(A, default=-1) + 1), b, t) if t else [()]:
                right = tuple(triangle(*b, v) - {b} for v in B)
                bbb = bb.union(*right)
                if any(p & W for p in right) or not valid(red, bbb):
                    continue
                yield a, b, red, bbb, front | back, left, right


def spare_tips(spine, spares):
    return frozenset(
        next(iter(set.union(*map(set, page)) - set(spine))) for page in spares
    )


def obstruction(shape, stats):
    """Can disjoint books prevent packing all named reds and one all-blue triangle?"""
    a, b, red, blue, front, left, right = shape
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
        # A danger that is an internal cross is already paid by the default.
        if danger & left_side and danger & right_side:
            continue
        if any(p & left_side and p & right_side for p in left + right):
            continue
        if not valid(red | {spine}, blue | spokes):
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

        allblue = [
            triangle(*v) for v in combinations(vertices, 3) if triangle(*v) <= blues
        ]
        groups.append(allblue)
        groups.sort(key=len)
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

    return visit(frozenset())


def run():
    if not __debug__:
        raise RuntimeError("Run without -O so every obstruction check is active")
    total_states = 0
    for n, m, expected in [(3, 0, (4, 0)), (3, 3, (116, 2))]:
        stats = Counter()
        survivors = []
        total = 0
        for shape in shapes5(n, m):
            total += 1
            if obstruction(shape, stats):
                a, b, _, _, _, left, right = shape
                assert m and 2 not in a and 2 not in b
                assert set(b) <= spare_tips(a, left) and set(a) <= spare_tips(b, right)
                survivors.append(
                    (
                        tuple(sorted(a)),
                        tuple(sorted(b)),
                        tuple(sorted(spare_tips(a, left))),
                        tuple(sorted(spare_tips(b, right))),
                    )
                )
        assert (total, len(survivors)) == expected
        total_states += stats["states"]
        print(
            "clean lists",
            n,
            m,
            "shapes",
            total,
            "survivors",
            len(survivors),
            "states",
            stats["states"],
        )
    print("Exact search states", total_states)


if __name__ == "__main__":
    run()
