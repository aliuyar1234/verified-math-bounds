"""Audit the new covers on actual signed graphs and on a large shared-tip gadget."""

from collections import Counter, defaultdict
from itertools import combinations, product

from r1_certificates import ids, masks, opposite, optimum_packings, union
from r1_stress import geometry, blue_orbits
from r2_stress import cuts
from r2_gadgets import atlas


def audit(n, graph, red, pp, q, ct, cutlist=None):
    edges = geometry(n)[0]
    index = {e: 1 << i for i, e in enumerate(edges)}

    def bit(u, v):
        return index[tuple(sorted((u, v)))]

    def ends(e):
        return edges[e.bit_length() - 1]

    ts = [t for t in masks(n) if t & graph == t]
    one = [t for t in ts if t & red]
    usedred = union(pp) & red
    pairs = [(next(a for a in pp if a & t & red), t) for t in q]
    paired = {a for a, _ in pairs}
    singles = [a for a in pp if a & red and a not in paired]
    W = union(singles) & ~red
    sp = [a & red for a, _ in pairs]
    opp = [opposite(a, b, edges) for a, b in pairs]
    full = [a | b for a, b in pairs]
    original = union(t for t in pp if t not in paired) | usedred
    known = union(e for e in opp if e & graph and not e & original)
    roots = [i for i, e in enumerate(opp) if e & graph & red & ~usedred]
    anchor = {value: i for i, value in enumerate(sp)}
    for i, value in enumerate(opp):
        anchor.setdefault(value, i)
    sat = {i for i, value in enumerate(opp) if anchor[value] != i}
    groups = defaultdict(list)
    remote = defaultdict(list)
    exceptional = defaultdict(list)
    low = {}
    classinfo = {}
    bare = rich = dreds = 0
    assigned = {}
    helpmask = union(e for e in opp if e in (t & red for t in singles))
    for single in singles:
        spine = single & red
        usable = [
            t
            for t in one
            if t & red == spine
            and not t & W
            and all(not (a & t and b & t) for a, b in pairs)
        ]
        low[spine] = tuple(usable)
        if len(usable) < 2:
            classinfo[spine] = "X"
            continue
        if len(usable) > 2:
            classinfo[spine] = "J"
            rich |= single & ~red
            continue
        tips = [
            next(
                iter(set.union(*(set(ends(1 << i)) for i in ids(t))) - set(ends(spine)))
            )
            for t in usable
        ]
        pair = bit(*tips)
        captured = []
        for u in ends(spine):
            legs = bit(u, tips[0]) | bit(u, tips[1])
            for i, block in enumerate(full):
                if pair in (sp[i], opp[i]) and block & legs == legs:
                    captured.append((u, i))
        pay = next(((u, i) for u, i in captured if i != anchor[pair]), None)
        if len(captured) == 2:
            assert pay and captured[0][1] != captured[1][1]
            classinfo[spine] = "T"
            u, i = pay
            assert i in sat
            groups[(i, u)].append(spine)
            assigned[spine] = tuple(usable)
            dreds |= spine
            ct["satellite singles"] += 1
        elif captured:
            assert len(captured) == 1
            u, _ = captured[0]
            (other,) = set(ends(spine)) - {u}
            (leg,) = [1 << i for i in ids(single & ~red) if other in edges[i]]
            classinfo[spine] = "A"
            i = captured[0][1]
            if sp[i] == pair and not (opp[i] & graph):
                exceptional[i].append(leg)
                classinfo[spine] = "Z"
            else:
                remote[pair].append(leg)
            ct["anchored singles"] += 1
        else:
            classinfo[spine] = "A"
            bare |= single & ~red
            ct["bare singles"] += 1

    # Perfectly correlated triangles may still use distinct outside red edges.
    base = original | known
    assert all(t & base for t in ts)
    paid = (base | union(full[i] for i in sat)) & ~(dreds & ~helpmask)
    assert all(t & paid for t in ts)
    satellite_ops = {opp[i] for i in sat}
    for group in groups:
        assert group[0] in sat and opp[group[0]] in satellite_ops
    allcuts = cuts(n) if cutlist is None else cutlist
    for cross in allcuts:
        drop = bare | rich
        drop |= union(leg for cohort in remote.values() for leg in cohort)
        for legs in exceptional.values():
            # Only actual outside-red adjacencies matter; their graph on these legs is a matching.
            conflicts = [
                (a, b)
                for a, b in combinations(legs, 2)
                if any(t & a and t & b and t & red & ~usedred for t in one)
            ]
            assert len({e for pair in conflicts for e in pair}) == 2 * len(conflicts)
            # Some false-false pairs may be payable duplicate roots. Including them
            # here would spoil the matching; the two-red argument already rules out
            # two real threats at one remote leg, including these pairs.
            omit = union(legs)
            for a, b in conflicts:
                if a & cross and b & cross:
                    omit &= ~a
            drop |= omit
        bought = ((graph & ~red) & ~cross) | (W & ~drop)
        rootfees = union(
            opp[i]
            for i in roots
            if any(t & red == opp[i] and not t & bought and t & full[i] for t in one)
        )
        extra = union(t & red for t in one if not t & (bought | usedred | rootfees))
        for j in ids(extra):
            assert sum(opp[i] == 1 << j for i in roots) >= 2
        rootfees |= extra
        rootsp = 0
        for i in roots:
            if sp[i] not in opp:
                rootsp |= sp[i]
                if not (pairs[i][0] & bought and pairs[i][1] & bought):
                    continue
                assert all(t & bought for t in one if t & red == sp[i])
        out = bought | (usedred & ~cross & ~rootsp) | rootfees
        for i in roots:
            if sp[i] & rootsp and not (pairs[i][0] & bought and pairs[i][1] & bought):
                out |= sp[i]
        assert all(t & out for t in ts)

        fixed = ((graph & ~red) & ~cross) | W
        optimized = fixed
        for (i, u), bids in groups.items():
            tips = ends(opp[i])
            spokes = (bit(u, tips[0]) | bit(u, tips[1])) & cross
            active = union(e for e in bids if any(not (t & fixed) for t in assigned[e]))
            optimized |= min((spokes, active), key=int.bit_count)
        for e, usable in assigned.items():
            assert all(t & optimized for t in usable)
        for t in one:
            if not t & optimized:
                optimized |= t & red
        assert all(t & optimized for t in ts)
        ct["cuts"] += 1
    rot_options = []
    owners = {}
    for i, f in enumerate(opp):
        if f & known:
            owners.setdefault(f, i)
    rep = set(owners.values())
    for i, (a, b) in enumerate(pairs):
        legs = (a | b) & ~red
        matchings = [
            (1 << j) | (1 << k)
            for j, k in combinations(ids(legs), 2)
            if set(edges[j]).isdisjoint(edges[k])
        ]
        assert len(matchings) == 2
        rot_options.append(matchings if i in rep else [0, *matchings, legs])
    tested = 0
    rot_sum = 0
    for choices in product(*rot_options):
        cover = union(t for t in pp if t not in paired) | union(choices)
        for i, S in enumerate(choices):
            if i not in rep:
                cover |= sp[i]
                if not S:
                    cover |= opp[i] & graph
        # Determine red savings from the final blue choices, independently of
        # how an opposite was accounted for. A deleted red must be fully covered.
        for j in singles:
            r = j & red
            if all(t & cover & ~red for t in one if t & r):
                cover &= ~r
        assert all(t & cover for t in ts)
        rot_sum += cover.bit_count()
        tested += 1
    ct["rotation covers"] += tested
    privhelpers = Counter(opp)
    size = Counter("A" if v == "Z" else v for v in classinfo.values())
    h = Counter()
    for spine, cl in classinfo.items():
        h["A" if cl == "Z" else cl] += privhelpers[spine]
    defect = len(pairs) - len(rep)
    missing = sum(not bool(f & graph) for f in opp)
    lhs16 = 16 * (3 * len(pp) - 2 * len(pairs) + len(rep)) + 36 * defect - 4 * missing
    lhs16 -= (
        8 * size["X"]
        + 4 * size["A"]
        + 8 * size["T"]
        + 2 * h["X"]
        + 3 * h["A"]
        + 2 * h["T"]
    )
    assert 16 * rot_sum <= tested * lhs16, (n, graph, red, pp, q, classinfo)
    ct["systems"] += 1
    return classinfo, privhelpers, missing


def census():
    ct = Counter()
    for n in range(1, 7):
        ts = masks(n)
        families = set()
        labeled = 0
        for g, orbit in blue_orbits(n):
            fam = tuple(t for t in ts if t & g == t)
            core = union(fam)
            rs = g
            while True:
                if all((t & rs).bit_count() <= 1 for t in fam):
                    labeled += orbit
                    families.add((core, rs & core))
                if not rs:
                    break
                rs = (rs - 1) & g
        for graph, red in families:
            fam = [t for t in ts if t & graph == t]
            weight = [1 + (1 + len(fam)) * bool(t & red) for t in fam]
            for pp in optimum_packings(fam, True, weight):
                rest = [t for t in fam if not t & (union(pp) & ~red)]
                for q in optimum_packings(rest):
                    audit(n, graph, red, pp, q, ct)
        print(
            "order",
            n,
            "admissible labeled",
            labeled,
            "families",
            len(families),
            flush=True,
        )
    print("Signed census", dict(ct))


def gadgets():
    ct = Counter()
    for k in (2, 3, 4, 5):
        n = 2 * k + 4
        face, edge = atlas(n)
        spares = [1, 2]
        fronts = [face(0, 4 + 2 * i, 5 + 2 * i) for i in range(k)]
        pages = [face(0, 3, s) for s in spares]
        dangers = [
            face(0, 5 + 2 * i, 5 + 2 * j)
            for i in range(k // 2)
            for j in range(k // 2, k)
        ]
        g = union(
            fronts
            + pages
            + dangers
            + [face(0, 4 + 2 * i, s) for i in range(k) for s in spares]
        )
        rs = (
            edge(0, 3)
            | union(edge(0, 4 + 2 * i) for i in range(k))
            | union(t & ~union(fronts) for t in dangers)
        )
        audit(n, g, rs, fronts + [pages[0]], [pages[1]], ct)
    # Two distinct capture books have the same missing opposite. Each single
    # connects one endpoint of each book. Their other tips are private.
    n = 10
    face, edge = atlas(n)
    pairs = [(face(a, b, 0), face(a, b, 1)) for a, b in ((2, 3), (4, 5))]
    fronts = [face(2, 4, 6), face(3, 5, 7)]
    rs = union(edge(a, b) for a, b in ((2, 3), (4, 5), (2, 4), (3, 5)))
    g = union(fronts) | union(a | b for a, b in pairs)
    faces = [t for t in masks(n) if t & g == t]
    assert len(next(optimum_packings(faces, False))) == 4
    audit(n, g, rs, fronts + [a for a, b in pairs], [b for a, b in pairs], ct)
    assert ct["satellite singles"] and ct["anchored singles"]
    print("Shared-tip gadgets", dict(ct))


if __name__ == "__main__":
    census()
    gadgets()
