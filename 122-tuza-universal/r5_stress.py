"""Independent graph-level tests for the Round 5 signed constructions."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product

from r1_certificates import ids, masks, opposite, optimum_packings, union
from r1_stress import geometry, blue_orbits, optima

if not __debug__:
    raise RuntimeError("Run without -O so the graph checks are active")


def layers(edges, red, packs, all_ties=True):
    """Maximize (c,d,f) jointly over the already tied (face,packing) options."""
    best = (-1,) * 3
    chosen = []
    for tag, graph, fam, pp in packs:
        s0 = tuple(t for t in fam if not t & (union(pp) & ~red))
        for q in optimum_packings(s0):
            if len(q) < best[0]:
                continue
            s1 = tuple(t for t in s0 if not t & (union(q) & ~red))
            for q1 in optimum_packings(s1):
                if (len(q), len(q1)) < best[:2]:
                    continue
                s2 = tuple(t for t in s1 if not t & (union(q1) & ~red))
                for q2 in optimum_packings(s2):
                    key = (len(q), len(q1), len(q2))
                    if key < best:
                        continue
                    if key > best:
                        best, chosen = key, []
                    safe = all(
                        not (
                            opposite(t, next(z for z in q if z & t & red), edges)
                            & red
                            & graph
                        )
                        for t in q1
                    )
                    if safe and (all_ties or not chosen):
                        chosen.append((tag, graph, fam, pp, s0, q, s1, q1, s2, q2))
    assert chosen, ("no safe optimum", best)
    return chosen


def frame(n, graph, red, fam, pp, q, later=()):
    red &= graph
    edges = geometry(n)[0]
    index = {v: 1 << i for i, v in enumerate(edges)}

    def ends(e):
        return edges[e.bit_length() - 1]

    def bit(u, v):
        return index[tuple(sorted((u, v)))]

    one = [t for t in fam if t & red]
    assert all((t & red).bit_count() <= 1 for t in fam)
    roots = union(pp) & red
    pairs = [(next(t for t in pp if t & v & red), v) for v in q]
    match = {t for t, v in pairs}
    singles = [t for t in pp if t & red and t not in match]
    W = union(singles) & ~red
    blue_singles = union(t for t in pp if not t & red)
    spine = [a & b for a, b in pairs]
    block = [a | b for a, b in pairs]
    ops = [opposite(a, b, edges) for a, b in pairs]
    owned = roots | W | blue_singles
    reps = {}
    for i, op in enumerate(ops):
        if op & graph and not op & owned:
            reps.setdefault(op, i)
    rep = set(reps.values())
    rr = {i for i in rep if ops[i] & red}
    rootbooks = {i for i in range(len(pairs)) if ops[i] & red and not ops[i] & roots}
    helpto = Counter(ops)
    Counter()
    singleinfo = {}
    preferred = defaultdict(set)
    p = Counter(
        m=len(pp),
        b=len(singles) + len(q),
        c=len(q),
        rho=len(rootbooks),
        r=len(rr),
        v=len(rep - rr),
        missing=sum(not op & graph for op in ops),
    )
    p["d"] = len(later)
    p["u"] = sum(op in {spine[i] for i in rootbooks} for op in ops)
    S = [t for t in fam if not t & (union(pp) & ~red)]
    private = {i for i, sp in enumerate(spine) if sum(bool(t & sp) for t in S) == 1}
    p["h0"] = len(private) - len(rootbooks)
    assert rootbooks <= private
    blue_reps = rep - rr
    assert all(
        i in private for i, op in enumerate(ops) if op in {spine[j] for j in blue_reps}
    )
    union(spine)
    for j in singles:
        e = j & red
        h = helpto[e]
        spare = [t for t in one if t & red == e and not t & W]
        usable = [t for t in spare if all(not (a & t and b & t) for a, b in pairs)]
        clean = [t for t in usable if not t & blue_singles]
        cap = []
        tips = ()
        if len(usable) == 2:
            tips = ends(opposite(*usable, edges))
            for u in ends(e):
                need = bit(u, tips[0]) | bit(u, tips[1])
                cap.extend((i, u) for i, B in enumerate(block) if need & B == need)
        cl = (
            "X"
            if len(usable) < 2
            else "J"
            if len(usable) > 2
            else "T"
            if len(cap) == 2
            else "A"
        )
        p[cl] += 1
        low = cl.lower()
        p["h" + low] += h
        p["j" + low] += int(bool(h))
        if cl != "J":
            p["s" + low] += F(1, (4 if cl == "X" else 8) * 4**h)
        if cl == "A":
            p["unc"] += int(not cap)
            if cap:
                i, _ = cap[0]
                p["Z"] += int(spine[i] == bit(*tips) and not ops[i] & graph)
                assert i not in rr
        if cl == "T":
            assert len({i for i, _ in cap}) == 2
            p["rt"] += int(any(i in rr for i, _ in cap))
            p["rall"] += int(any(i in rep for i, _ in cap))
            pair = bit(*tips)
            if pair & red and pair in {v & red for v in singles}:
                p["tbig"] += 1
            else:
                p["tother"] += 1
        if cl == "X":
            hits = (
                []
                if not clean
                else [
                    (i, clean[0] & B & ~red)
                    for i, B in enumerate(block)
                    if clean[0] & B & ~red
                ]
            )
            assert not clean or hits
            if clean and len(hits) == 1:
                i, s = hits[0]
                assert s.bit_count() == 1
                preferred[i].add(s)
                p["xr" if i in rr else "xs"] += 1
                assert spine[i] not in {t & red for t in later}
            else:
                p["xd"] += 1
        if cl == "J":
            p["jgood" if len(clean) >= 3 else "jlow"] += 1
        singleinfo[e] = (j, usable, clean, cl, cap)
    for i, E in preferred.items():
        assert all(sum(bool(t & e) for e in E) <= 1 for t in pairs[i])
        if i in rr:
            assert len({u for e in E for u in ends(e)}) == 2 * len(E)
    exceptional_blue = 0
    for sp, (_, usable, clean, cl, cap) in singleinfo.items():
        if cl != "A" or len(cap) != 1 or cap[0][0] not in blue_reps or len(clean) != 2:
            continue
        i, u = cap[0]
        w = next(x for x in ends(sp) if x != u)
        st = opposite(*usable, edges)
        remote = [bit(w, t) for t in ends(st)]
        if all(any(e & B for B in block) for e in remote):
            continue
        assert st == ops[i] and sum(any(e & B for B in block) for e in remote) == 1
        receivers = [j for j, B in enumerate(block) if B & st]
        assert len(receivers) == 1
        j = receivers[0]
        assert w in ends(ops[j]) and w not in ends(st)
        exceptional_blue += 1
    assert exceptional_blue <= p["v"]
    p["exceptional_blue"] = exceptional_blue
    assert p["rt"] <= 2 * (p["rho"] - p["r"] + p["u"])
    assert p["rall"] <= 2 * (p["rho"] - p["r"] + p["h0"] - p["v"])
    return p, dict(
        pairs=pairs,
        spine=spine,
        block=block,
        ops=ops,
        rep=rep,
        rr=rr,
        private=private,
        preferred=preferred,
        info=singleinfo,
        W=W,
        blue=blue_singles,
        base=owned,
    )


def probability(n, g, red, fam, p, a, ct, allrep, bias, q):
    """Enumerate all book decisions, price the actual union, and check its first moment."""
    edges = geometry(n)[0]
    R = a["rep"] if allrep else a["rr"]
    opts = []
    info = a["info"]
    for i, (l, r) in enumerate(a["pairs"]):
        bl = (l | r) & ~red
        if i not in R:
            opts.append([(0, 1 - q), (bl, q)])
            continue
        ms = [
            (1 << j) | (1 << k)
            for j, k in combinations(range(len(edges)), 2)
            if bl & (1 << j) and bl & (1 << k) and set(edges[j]).isdisjoint(edges[k])
        ]
        if i in a["rr"]:
            marked = union(a["preferred"].get(i, set()))
            ms.sort(key=lambda m: (marked & ~m).bit_count())
            assert marked & ~ms[0] == 0
            opts.append([(ms[0], bias), (ms[1], 1 - bias)])
        else:
            opts.append([(m, F(1, 2)) for m in ms])
    total = mass = F(0)
    for choices in product(*opts):
        wt = F(1)
        paid = a["blue"] | a["W"] | union(info)
        for i, (buy, prob) in enumerate(choices):
            wt *= prob
            paid |= buy
            if i not in R:
                paid |= a["spine"][i]
        if not allrep:
            paid |= union(a["ops"][i] for i in a["rep"] - R)
        for i, (buy, _) in enumerate(choices):
            op = a["ops"][i]
            if (
                i not in R
                and op & g
                and any(
                    not t & paid
                    for t in fam
                    if t & op and t & (a["block"][i]) and t & ~(a["block"][i] | op) == 0
                )
            ):
                paid |= op
        for sp, (front, spares, clean, cl, cap) in info.items():
            if all(t & paid & ~red for t in fam if t & sp):
                paid &= ~sp
        assert all(t & paid for t in fam)
        total += wt * paid.bit_count()
        mass += wt
        ct["weighted rotation configurations"] += 1
    assert mass == 1
    base = (a["base"] | (union(a["ops"]) & g)).bit_count()
    lo = min(q, 1 - bias)
    dbl = lo * (2 - lo)
    tau = q * (2 - q)
    repair = p["rho"] - p["r"] + (p["h0"] - p["v"] if allrep else p["u"])
    expense = base + 4 * q * (p["c"] - len(R)) + (1 - q) * repair
    x = q * p["xs"] + bias * p["xr"] + dbl * p["xd"]
    A = q * p["A"] - (q - lo**2) * p["unc"]
    T = tau * p["T"] - (tau - q) * p["rall" if allrep else "rt"]
    if allrep:
        A -= q * p["v"] / 2
    for k, value, maxval in [("x", x, max(q, bias, dbl)), ("a", A, q), ("t", T, tau)]:
        # Keep a spine if any helper is empty. The secant at one and two helpers bounds this probability.
        loss = maxval * ((1 - q) ** 2 * p["j" + k] + q * (1 - q) * p["h" + k])
        expense -= value - loss
    expense -= lo**2 * (p["jlow"] - (1 - q) * p["hj"])
    assert total <= expense, (total, expense, p)


def default_tests(n, graph, red, fam, p, a, counts, do_cuts=True):
    edges = geometry(n)[0]
    pp = a["pairs"]
    allblue = a["blue"]
    info = a["info"]
    cover = a["base"] | (union(a["ops"]) & graph)
    assert all(t & cover for t in fam)
    rich = [(sp, data) for sp, data in info.items() if len(data[2]) >= 3]
    # The potential conflict relation uses only front tips and actual clean lists.
    conflict = []
    for (sp, (t, _, ls, _, _)), (sq, (v, _, rs, _, _)) in combinations(rich, 2):
        fronttip = lambda tri, sp: (
            set().union(*(edges[i] for i in ids(tri))) - set(edges[sp.bit_length() - 1])
        ).pop()
        ltips = {fronttip(g, sp) for g in ls}
        rtips = {fronttip(g, sq) for g in rs}
        if (
            len(ls) == len(rs) == 3
            and fronttip(t, sp) == fronttip(v, sq)
            and set(edges[sq.bit_length() - 1]) <= ltips
            and set(edges[sp.bit_length() - 1]) <= rtips
        ):
            conflict.append((t & ~red, v & ~red))
    assert len({l for pair in conflict for l in pair}) == 2 * len(conflict)
    if do_cuts and rich:
        from r2_stress import cuts

        for cross in cuts(n):
            drop = union(v[0] & ~red for sp, v in rich) & cross
            for u, v in conflict:
                drop &= ~min((u & cross, v & cross), key=int.bit_count)
            fixed = (cover & ~drop) | (union(a["ops"]) & graph)
            assert all(t & fixed for t in fam)
            counts["rich cuts"] += 1
    opts = []
    helpers = {i for i, op in enumerate(a["ops"]) if op in info}
    for i, (u, v) in enumerate(pp):
        bl = (u | v) & ~red
        mt = [
            (1 << j) | (1 << k)
            for j, k in combinations(ids(bl), 2)
            if set(edges[j]).isdisjoint(edges[k])
        ]
        if i in a["rep"]:
            opts.append(mt)
        elif i in helpers:
            opts.append([u & ~red, v & ~red])
        else:
            opts.append([0, *mt, bl])
    comps = union(e for i, E in a["preferred"].items() if i not in a["rr"] for e in E)
    cost = patched_cost = total = 0
    for options in product(*opts):
        x = allblue | a["W"] | union(info) | union(options)
        for i, chosen in enumerate(options):
            if i not in a["rep"]:
                x |= a["spine"][i]
                if not chosen:
                    x |= a["ops"][i] & graph
        for sp in info:
            if all(t & x & ~red for t in fam if t & sp):
                x &= ~sp
        assert all(t & x for t in fam)
        counts["rotated covers"] += 1
        cost += x.bit_count()
        patched = x | comps
        for sp in info:
            if all(t & patched & ~red for t in fam if t & sp):
                patched &= ~sp
        assert all(t & patched for t in fam)
        patched_cost += patched.bit_count()
        total += 1
    pr = p["c"] - p["r"] - p["v"]
    h = sum(p["h" + k] for k in "xatj")
    d0 = cover.bit_count()
    allowance = (
        d0
        + 2 * pr
        + F(pr - p["missing"] - h, 4)
        - F(p["X"] + p["T"], 2)
        - F(p["xd"] + p["A"] + p["jlow"], 4)
    )
    assert cost <= total * allowance
    assert patched_cost <= total * (
        allowance + p["c"] - p["r"] - p["d"] - F(p["xs"], 2)
    )


def audit(n, red, record, counts, do_cuts=True):
    _, graph, fam, pp, s0, q, s1, q1, s2, q2 = record
    p, a = frame(n, graph, red, fam, pp, q, q1)
    g0 = graph & ~(union(pp) & ~red)
    p1, a1 = frame(n, g0, red, s0, q, q1, q2)
    assert p1["r"] == p1["rho"] == p1["v"] == 0 and p1["missing"] == len(q1)
    for k in ("X", "A", "T", "J", "unc", "r"):
        p["i" + k.lower()] = p1[k]
    p["d"] = len(q1)
    p["f"] = len(q2)
    p["h1"] = sum(sum(bool(t & r & red) for t in s1) == 1 for r in q1)
    p["h2"] = sum(sum(bool(t & r & red) for t in s2) == 1 for r in q2)
    default_tests(n, graph, red, fam, p, a, counts, do_cuts)
    if do_cuts:
        for allrep, bias, rate in [
            (False, F(5, 6), F(1, 6)),
            (True, F(7, 12), F(5, 12)),
            (True, F(1, 2), F(1, 2)),
        ]:
            probability(n, graph, red, fam, p, a, counts, allrep, bias, rate)
        # Every residual upper bound is also tested against the actual minimum transversal.
        cost = optima(tuple(tuple(ids(t)) for t in s0))[1]
        h = p["rho"] + p["h0"]
        c = p["c"]
        d = p["d"]
        f = p["f"]
        assert cost <= 3 * c - 2 * d - h - 2 * p["ij"] - F(p["ia"], 2) - F(
            3 * p["iunc"], 2
        )
        for qval in (F(1, 3), F(7, 12)):
            lo = qval
            hi = lo * (2 - lo)
            assert (
                cost
                <= 3 * c
                - 2 * d
                + 2 * d * (hi + lo)
                - 2 * f * (hi - lo)
                - hi * p["ix"]
                - lo * lo * p["ia"]
                - hi * hi * p["it"]
                - (1 - hi) * h
            )
    counts["signed systems"] += 1
    for k in (
        "X",
        "A",
        "J",
        "T",
        "xr",
        "xs",
        "xd",
        "jgood",
        "jlow",
        "rt",
        "rall",
        "f",
        "d",
    ):
        counts["occurrences " + k] += p[k]
    return p


def census():
    counts = Counter()
    total = 0
    for n in range(1, 7):
        families = set()
        labeled = 0
        for g, orbit in blue_orbits(n):
            fam = tuple(t for t in masks(n) if t & g == t)
            core = union(fam)
            rs = g
            while True:
                if all((t & rs).bit_count() <= 1 for t in fam):
                    families.add((core, rs & core))
                    labeled += orbit
                if not rs:
                    break
                rs = (rs - 1) & g
        for graph, red in sorted(families):
            fam = tuple(t for t in masks(n) if t & graph == t)
            weight = [1 + (1 + len(fam)) * bool(t & red) for t in fam]
            packs = (
                (None, graph, fam, pp) for pp in optimum_packings(fam, True, weight)
            )
            for rec in layers(geometry(n)[0], red, packs):
                audit(n, red, rec, counts)
        total += labeled
        print(
            "order",
            n,
            "admissible labeled",
            labeled,
            "triangle cores",
            len(families),
            flush=True,
        )
    print("Signed inputs", total, "checks", dict(sorted(counts.items())), flush=True)


if __name__ == "__main__":
    census()
