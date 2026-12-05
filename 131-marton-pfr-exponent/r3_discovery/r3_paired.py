"""Generate three-pair cyclic-triple diagrams with literal paired-block symmetries."""

from r3_search import *
from r3_cert import pair_key, pair_mask
from r2_search import freeze
from itertools import product


def mine():
    s = old.Search.empty("inner")
    for n in json.loads(Path("r3_final_support.json").read_text())["inner"]:
        register(s, freeze(n))
    # Three independent cyclic triples. Exhaust degree-three scalar quotients
    # after conditioning on zero or one coordinate from each pair.
    for pattern in ((1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2), (1, 2, 3), (2, 3, 3)):
        for labels in [(), (0,), (1,), (0, 1), (0, 2), (0, 1, 2)]:
            W = tuple(((2 if pattern[i] == 1 else 1) << (2 * i)) for i in labels)

            def lv(v):
                return sum(pattern[i] << (2 * i) for i in indices(v))

            def lift(w):
                return space(W + tuple(lv(v) for v in w))

            for t in SMALL:
                pls = list(hyperplanes(t))
                top = lift(t)
                for (u, _), (z, _) in combinations(pls, 2):
                    s.push(("psub", lift(u), lift(z)))
                for w, v in pls:
                    ww = lift(w)
                    vv = lv(v)
                    f = (ww, vv)
                    for sub, b in hyperplanes(w):
                        kk = lift(sub)
                        s.branch(("pcyc", ww, vv, kk))
                        for shift in (0, b):
                            for tag in ("pcond", "prevcond"):
                                s.push((tag, ww, vv, kk, lv(shift)))
                    if pair_mask(supp(ww) | vv).bit_count() <= 2:
                        s.inverse(("pmatch", f))
                    for bit in (3, 12, 48):
                        if any((r & bit and r & ~bit) for r in ww) or not (
                            vv & bit and vv & ~bit
                        ):
                            continue
                        g = (tuple(r for r in ww if r & bit), vv & bit)
                        h = (tuple(r for r in ww if r & ~bit), vv & ~bit)
                        if not reduce(g[1], g[0]) or not reduce(h[1], h[0]):
                            continue
                        for tag in ("pconv", "prevconv"):
                            s.push((tag, g, h))
                            s.push((tag, h, g))
    d = json.load(open("r3_final_profile.json"))
    c = F(d["c"])
    ab = [tuple(map(F, a)) for a in d["curve"]][::5]
    p = StaticSolver(s, float(c), np.asarray(ab, float))
    print("lp", len(p.rows), len(p.idx), flush=True)
    ns = set()
    for t in (0.3, 0.6, 0.85, 0.98, 0.15):
        v, _, sol = p.solve(t, 1 - t)
        for i, z in enumerate(sol.row_dual[:-2]):
            if z >= -1e-8:
                continue
            n = p.rows[p.active[i]][0]
            ns.add(n[:-1] if n[0] in BRANCH else n)
        Path("r3_paired_support.json").write_text(
            json.dumps({"inner": sorted(ns, key=repr)}, separators=(",", ":"))
        )
        print(t, v, {n[0] for n in ns if n[0].startswith("p")}, flush=True)


if __name__ == "__main__":
    mine()
