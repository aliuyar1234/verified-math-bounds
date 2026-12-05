"""Targeted signed instances and exact expected-cost checks for the new covers."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations

from r1_certificates import masks, optimum_packings, union
from r1_stress import geometry
from r2_gadgets import atlas
from r5_stress import frame, default_tests, layers, audit, probability


def example(n, singles, books, extra, red_other=()):
    tri, edge = atlas(n)
    front = [tri(*v) for v in singles] + [tri(x, y, tips[0]) for x, y, tips in books]
    q = [tri(x, y, tips[1]) for x, y, tips in books]
    q1 = [tri(x, y, tips[2]) for x, y, tips in books if len(tips) >= 3]
    q2 = [tri(x, y, tips[3]) for x, y, tips in books if len(tips) >= 4]
    red = (
        union(edge(*v[:2]) for v in singles)
        | union(edge(x, y) for x, y, tips in books)
        | union(edge(*v) for v in red_other)
    )
    g = union(front + q + q1 + q2) | union(edge(*v) for v in extra) | red
    fam = tuple(t for t in masks(n) if t & g == t)
    return n, g, red, fam, front, q, q1, q2


def manual(data, ct, checks=None, check_max=True):
    n, g, red, fam, pp, q, q1, q2 = data
    w = [1 + (1 + len(fam)) * bool(t & red) for t in fam]
    sc = lambda pack: (sum(bool(t & red) for t in pack), len(pack))
    assert sc(pp) == sc(next(optimum_packings(fam, False, w)))
    if check_max:
        opts = layers(
            geometry(n)[0],
            red,
            ((None, g, fam, v) for v in optimum_packings(fam, True, w)),
            False,
        )
        rec = opts[0]
        assert (len(q), len(q1), len(q2)) == (len(rec[5]), len(rec[7]), len(rec[9]))
    p, a = frame(n, g, red, fam, pp, q, q1)
    default_tests(n, g, red, fam, p, a, ct)
    for allrep, bias, qval in [
        (False, F(5, 6), F(1, 6)),
        (True, F(7, 12), F(5, 12)),
        (True, F(1, 2), F(1, 2)),
    ]:
        probability(n, g, red, fam, p, a, ct, allrep, bias, qval)
    if checks:
        for name, value in checks.items():
            assert p[name] == value, (name, p[name], value)
    ct["manual signed frames"] += 1
    return p, a


def inner_prices(data, ct):
    n, g, red, fam, pp, q, q1, q2 = data
    params, structure = frame(n, g, red, fam, pp, q, q1)
    assert all(t & red for t in fam) and params["missing"] == len(q)
    opts = [
        1 << i
        for i in range(len(geometry(n)[0]))
        if (union(structure["block"]) & ~red) & (1 << i)
    ]
    preferred = union(v for group in structure["preferred"].values() for v in group)
    lo = F(7, 12)
    hi = lo * (2 - lo)
    mass = expected = F(0)
    for sub in range(1 << len(opts)):
        wt = F(1)
        paid = structure["W"] | union(structure["spine"])
        for j, e in enumerate(opts):
            rate = hi if e & preferred else lo
            if sub & (1 << j):
                paid |= e
                wt *= rate
            else:
                wt *= 1 - rate
        for e in structure["info"]:
            if any(not t & paid for t in fam if t & e):
                paid |= e
        assert all(t & paid for t in fam)
        mass += wt
        expected += wt * paid.bit_count()
        ct["biased residual configurations"] += 1
    c = len(pp)
    d = len(q)
    f = len(q1)
    h = sum(sum(bool(t & z & red) for t in fam) == 1 for z in pp)
    price = (
        3 * c
        - 2 * d
        + 2 * (lo + hi) * d
        - 2 * f * (hi - lo)
        - hi * params["X"]
        - (1 - hi) * h
        - lo**2 * params["A"]
        - hi**2 * params["T"]
    )
    assert mass == 1 and expected <= price


def main():
    ct = Counter()
    # Genuine shared-front dangerous all-blue triangles. The four support books are the actual blockers.
    for shared in (False, True):
        last = 5 if shared else 6
        off = 6 if shared else 7
        books = (
            [
                (0, off, (1, 5)),
                (1, off + 1, (3, last)),
                (3, off + 2, (4, 5)),
                (4, off + 3, (0, last)),
            ]
            if shared
            else [
                (0, off, (4, 5)),
                (1, off + 1, (0, last)),
                (3, off + 2, (1, 5)),
                (4, off + 3, (3, last)),
            ]
        )
        extra = [(u, v) for u in (0, 3) for v in (1, 4, 5)] + [
            (u, last) for u in (1, 4)
        ]
        data = example(off + 4, [(0, 3, 2), (1, 4, 2)], books, extra)
        p, a = manual(data, ct, {"jgood": 2})
        n, g, red, fam, pp, q, q1, q2 = data
        bare = (a["base"] | (union(a["ops"]) & g)) & ~a["W"]
        assert any(not t & bare and not t & red for t in fam)
    # A sole-contact spoke in a red representative, and in an ordinary book.
    for ext in ([], [(2, 3)]):
        manual(
            example(7, [(2, 4, 6)], [(0, 1, (2, 3))], [(0, 4)], ext),
            ct,
            {"xr" if ext else "xs": 1},
        )
    # Two distinct capture books with one common absent opposite.
    manual(
        example(8, [(2, 4, 6), (3, 5, 7)], [(2, 3, (0, 1)), (4, 5, (0, 1))], []),
        ct,
        {"T": 2},
    )
    # Two books share the red spine of another single. Their pages hit every unusable cross.
    manual(
        example(
            9, [(2, 4, 6), (3, 5, 7), (0, 1, 8)], [(2, 3, (0, 1)), (4, 5, (0, 1))], []
        ),
        ct,
        {"T": 2, "hx": 2},
    )
    # Shared charged opposite: two red representative captures attain the factor two.
    manual(
        example(
            8, [(2, 4, 6), (3, 5, 7)], [(2, 3, (0, 1)), (4, 5, (0, 1))], [], [(0, 1)]
        ),
        ct,
        {"T": 2, "rt": 2},
    )
    # The captured endpoint is a tip of a triple with absent opposite.
    zcase = example(6, [(2, 4, 5)], [(0, 1, (2, 3, 4))], [])
    manual(zcase, ct, {"Z": 1})
    inner_prices(zcase, ct)
    # Two distinct lone contacts give two uncaptured alternatives of one single.
    unc = example(9, [(0, 1, 2)], [(0, 5, (3, 7)), (0, 6, (4, 8))], [(1, 3), (1, 4)])
    manual(unc, ct, {"unc": 1})
    inner_prices(unc, ct)
    inner_prices(
        example(8, [(2, 4, 6), (3, 5, 7)], [(2, 3, (0, 1)), (4, 5, (0, 1))], []), ct
    )
    inner_prices(example(7, [(2, 4, 6)], [(0, 1, (2, 3))], [(0, 4)]), ct)
    # A duplicate blue charge and helpers on each kind of representative spine.
    manual(
        example(8, [(2, 4, 6), (3, 5, 7)], [(2, 3, (0, 1)), (4, 5, (0, 1))], [(0, 1)]),
        ct,
        {"T": 2, "v": 1, "rall": 2},
    )
    for isred in (False, True):
        data = example(
            8,
            [(2, 4, 6), (3, 5, 7)],
            [(0, 1, (2, 3)), (4, 5, (0, 1))],
            [(2, 3)],
            [(2, 3)] if isred else [],
        )
        manual(data, ct, {"T": 2, "rall": 2, "u": int(isred)})
    # Dropping a rich leg really exposes a blue opposite on its two internal crosses.
    books = [(3, 4, (0, 2))] + [(0, 8 + i, (5 + i, 11 + i)) for i in range(3)]
    data = example(14, [(0, 1, 2)], books, [(1, 5), (1, 6), (1, 7)])
    p, a = manual(data, ct, {"jgood": 1})
    _, g, red, fam, pp, q, q1, q2 = data
    _, edge = atlas(14)
    op = edge(0, 2)
    assert op in a["ops"]
    base = a["base"] | (union(a["ops"]) & g)
    assert any(not t & (base & ~op) for t in fam)
    # A paid blue opposite is on a spoke of a second blue representative. The fourth vertex is its other tip.
    # The remote spare legs are a spoke and the second blue opposite, respectively.
    manual(
        example(9, [(0, 7, 8)], [(0, 1, (2, 3)), (2, 6, (3, 7))], [(3, 7)]),
        ct,
        {"A": 1, "v": 2, "exceptional_blue": 1},
    )
    # A helper of a blue representative with a successor. A third page strictly improves the lexicographic packing.
    priv = example(10, [], [(0, 1, (2, 3)), (4, 5, (0, 1)), (2, 7, (3, 8))], [])
    _, a = manual(priv, ct)
    assert 1 in a["private"]
    n, g, red, fam, pp, q, q1, q2 = priv
    tri, edge = atlas(n)
    g |= tri(4, 5, 9)
    fam = [t for t in masks(n) if t & g == t]
    ww = [1 + (1 + len(fam)) * bool(t & red) for t in fam]
    win = next(optimum_packings(fam, False, ww))
    assert len(win) > len(pp) and sum(bool(t & red) for t in win) >= len(pp)
    # A genuine fourth page. The two other tip pairs can both be red, whereas their third pair is absent.
    deep = example(8, [(2, 3, 6), (2, 4, 7)], [(0, 1, (2, 3, 4, 5))], [])
    n, g, red, fam, pp, q, q1, q2 = deep
    ww = [1 + (1 + len(fam)) * bool(t & red) for t in fam]
    opts = layers(
        geometry(n)[0],
        red,
        ((None, g, fam, v) for v in optimum_packings(fam, True, ww)),
    )
    for opt in opts:
        audit(n, red, opt, ct)
    assert {
        bool((1 << geometry(n)[0].index(e)) & red) for e in combinations((2, 3, 4), 2)
    } == {False, True}
    tower = example(6, [], [(0, 1, (2, 3, 4, 5))], [])
    n, g, red, fam, pp, q, q1, q2 = tower
    ww = [1 + (1 + len(fam)) * bool(t & red) for t in fam]
    opts = layers(
        geometry(n)[0],
        red,
        ((None, g, fam, v) for v in optimum_packings(fam, True, ww)),
    )
    assert all(len(record[9]) == 1 for record in opts)
    for record in opts:
        audit(n, red, record, ct)
    print("Targeted gadget checks", dict(sorted(ct.items())))


if __name__ == "__main__":
    main()
