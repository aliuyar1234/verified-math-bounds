"""Evaluate every certified row on actual graph optima and construct the lifted covers."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

from r1_certificates import ids, masks, opposite, optimum_packings, union
from r1_stress import blue_orbits, geometry, optima
from r2_stress import book_systems
from r3_systems import alternate
from r4_certificates import ROWS
from r4_stress import audit as signed_audit


def topdata(top):
    return dict(
        N=len(top),
        a=sum(len(book) > 1 for book in top),
        F=sum(len(book) == 4 for book in top),
        z=sum(len(book) == 3 for book in top),
    )


def check(n, graph, all_ties, ct):
    edges = geometry(n)[0]
    ts = [t for t in masks(n) if t & graph == t]
    nu, tau = optima(tuple(tuple(ids(t)) for t in ts))
    score, first = book_systems(ts, graph, edges, all_ties)
    first = list(first)
    _, most = alternate(ts, graph, edges, True, all_ties)
    most = list(most)
    _, least = alternate(ts, graph, edges, False, False)
    H = sum(len(book) == 4 for book in next(least))
    B0 = most[0]
    fixed = dict(
        n=nu,
        t=tau,
        H=H,
        M=len(B0),
        o=sum(len(book) == 2 for book in B0),
        L=sum(len(book) == 4 for book in B0),
        **topdata(first[0]),
    )
    for mode, tops in (("B", most), ("C", first)):
        for top in tops:
            globalvars = fixed.copy()
            if mode == "C":
                globalvars.update(topdata(top))
            marks = [book for book in top if len(book) == 4]
            blocks = list(map(union, marks))
            multi = [book for book in top if len(book) in (2, 3)]
            singles = [book[0] for book in top if len(book) == 1]
            for orientation in product(
                *(permutations(b) if all_ties else [b] for b in multi)
            ):
                backs = union(b[1] for b in orientation)
                blue = union(singles) | union(b[0] for b in orientation) | union(blocks)
                red = graph & ~blue
                best = (-1, -1, -1)
                options = []
                for faces in [()] if mode == "B" else product(*marks):
                    prefix = backs | union(faces)
                    out = [t for t in ts if not t & prefix]
                    internal = {t for book in marks for t in book}
                    # Lex (one-red, size, number of internal blue singles).
                    base = len(ts) + 1
                    ws = [
                        base * base * bool(t & red)
                        + base
                        + int(mode == "B" and t in internal)
                        for t in out
                    ]
                    for pp in optimum_packings(out, all_ties, ws):
                        key = (
                            sum(bool(t & red) for t in pp),
                            len(pp),
                            sum(t in internal for t in pp),
                        )
                        if key > best:
                            best = key
                            options = []
                        if key == best:
                            options.append((faces, prefix, out, pp))
                for faces, prefix, out, pp in options if all_ties else options[:1]:
                    NR = union(pp) & red
                    S = [t for t in out if not t & (union(pp) & blue)]
                    for q in optimum_packings(S, all_ties):
                        pairs = [
                            (next(t for t in pp if t & back & red), back) for back in q
                        ]
                        Psingles = [t for t in pp if t not in {a for a, b in pairs}]
                        basepaid = NR | union(Psingles)
                        spp = [t & red for t in q]
                        raw = [opposite(a, b, edges) & graph for a, b in pairs]
                        op = [f & ~prefix for f in raw]
                        rs = {f for f in op if f and f & red and not f & NR}
                        vs = {f for f in op if f and f & blue and not f & basepaid}
                        rho = sum(f in rs for f in op)
                        h0 = sum(sum(bool(t & e) for t in S) == 1 for e in spp) - rho
                        rootsp = {e for e, f in zip(spp, op) if f in rs}
                        u = sum(f in rootsp for f in op)
                        classes, helpers, missing = signed_audit(
                            n, graph & ~prefix, red, pp, q, ct, []
                        )
                        p = dict(
                            m=len(pp),
                            b=best[0],
                            c=len(q),
                            rho=rho,
                            r=len(rs),
                            v=len(vs),
                            h0=h0,
                            u=u,
                            missing=missing,
                        )
                        for kind in ("X", "A", "T", "J"):
                            spines = [
                                e
                                for e, cl in classes.items()
                                if cl == kind or (kind == "A" and cl == "Z")
                            ]
                            p[kind] = len(spines)
                            if kind != "J":
                                k = kind.lower()
                                p["h" + k] = sum(helpers[e] for e in spines)
                                p["j" + k] = sum(bool(helpers[e]) for e in spines)
                                p["s" + k] = sum(
                                    Fraction(
                                        1, (4 if kind == "X" else 8) * 4 ** helpers[e]
                                    )
                                    for e in spines
                                )
                        p["Z"] = sum(cl == "Z" for cl in classes.values())
                        cover = prefix | basepaid | union(op)
                        assert all(t & cover for t in ts)
                        lost = 0
                        hitsC = []
                        savings = 0
                        for i, block in enumerate(blocks):
                            face = (
                                next((t for t in pp if t & block == t), 0)
                                if mode == "B"
                                else faces[i]
                            )
                            if not face:
                                continue
                            hit = (union(pp) | union(q)) & block & ~face
                            if mode == "C":
                                hitsC.append(hit.bit_count())
                            if hit.bit_count() > 1:
                                continue
                            matching = next(
                                (1 << j) | (1 << k)
                                for j, k in combinations(ids(block), 2)
                                if set(edges[j]).isdisjoint(edges[k])
                                and hit & ~((1 << j) | (1 << k)) == 0
                            )
                            cover = (cover & ~face) | matching
                            lost |= face & ~matching
                            savings += 1 + (mode == "C" and bool(hit))
                        extra = union(raw) & lost
                        assert extra.bit_count() <= h0 - len(vs) - u
                        assert all(t & (cover | extra) for t in ts)
                        if mode == "B":
                            assert savings >= 2 * H - (len(pp) - best[0])
                        else:
                            globalvars["y"] = sum(hitsC)
                            globalvars.update(
                                {"k" + str(j): hitsC.count(j) for j in range(4)}
                            )
                        tail = [t for t in S if not t & (union(q) & blue)]
                        for q1 in optimum_packings(tail, all_ties):
                            p["d"] = len(q1)
                            p["h1"] = sum(
                                sum(bool(t & s & red) for t in tail) == 1 for s in q1
                            )
                            vals = globalvars | {mode + k: v for k, v in p.items()}
                            for key, row in ROWS.items():
                                if (
                                    key[0] in "BC"
                                    and key[2:] != "N"
                                    and key != "B.top"
                                    and key[0] != mode
                                ):
                                    continue
                                assert sum(v * vals[k] for k, v in row.items()) <= 0, (
                                    key,
                                    n,
                                    graph,
                                    vals,
                                )
                                ct["row checks"] += 1
                            ct["full systems " + mode] += 1
    ct["graphs"] += 1


if __name__ == "__main__":
    ct = Counter()
    for n in range(1, 7):
        total = 0
        for g, orbit in blue_orbits(n):
            total += orbit
            check(n, g, True, ct)
        assert total == 1 << len(geometry(n)[0])
    print("Uncolored graph census", dict(ct), flush=True)
    ct = Counter()
    rng = Random(1220401)
    for n in range(7, 11):
        for i in range(30):
            density = rng.uniform(0.25, 0.55)
            graph = sum(
                1 << j for j in range(len(geometry(n)[0])) if rng.random() < density
            )
            check(n, graph, False, ct)
    print("Seeded additional graphs", dict(ct))
