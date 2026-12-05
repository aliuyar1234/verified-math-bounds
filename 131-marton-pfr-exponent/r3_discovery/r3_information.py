"""Price information about the shared cyclic label through disjoint observations."""

from r3_search import *
from r2_search import freeze
from r3_lift import chosen
import os


def caps(s, w, extra=()):
    if not w or 1 in w:
        return
    t = space(tuple(v >> 1 for v in w))
    idx = tuple(indices(supp(t)))
    if not idx:
        return
    # A C-bit assignment to the inputs realizes each raw observation in w.
    piv = tuple((v >> 1).bit_length() - 1 for v in w)
    mask = sum((r & 1) << j for r, j in zip(w, piv))
    free = set(idx) - set(piv)
    assignments = {mask}
    for j in sorted(free)[:8]:
        assignments.add(
            mask ^ (1 << j) ^ sum(1 << p for r, p in zip(w, piv) if r >> (j + 1) & 1)
        )
    allmask = supp(t)
    cuts = set(1 << j for j in idx)
    cuts.update(sum(1 << j for j in idx[:a]) for a in range(1, len(idx)))
    cuts.update(r for r in t)
    cuts.update(extra)
    cuts.update(parts(t))
    cuts = {min(q & allmask, allmask ^ (q & allmask)) for q in cuts} - {0}
    for q in cuts:
        for m in assignments:
            blocks = []
            for b in (q, allmask ^ q):
                z = space(
                    tuple(((v & b) << 1) | ((v & b & m).bit_count() % 2) for v in t)
                )
                if z:
                    blocks.append(z)
            s.push(("uinfo", w, tuple(blocks)))
    for m in list(assignments)[:3]:
        blocks = tuple(((1 << (j + 1)) | ((m >> j) & 1),) for j in idx)
        if len(blocks) <= 33:
            s.push(("uinfo", w, blocks))


def star(s, base, n):
    w, v = base
    l = (supp(w) | v).bit_length()
    if l * n > 34:
        return
    copies = [shifted(base, j * l) for j in range(n)]
    labels = space(tuple(r << 1 for z, u in copies for r in z))
    vbits = (1, *(u << 1 for z, u in copies))

    def lv(mask):
        return sum(vbits[j] for j in indices(mask))

    def lift(z):
        return space(labels + tuple(lv(r) for r in z))

    for tb in old.spaces(n + 1, ("C",) + ("X",) * n):
        tp = lift(tb)
        pls = list(hyperplanes(tb))
        if tp and 1 not in tp:
            s.push(("drop", tp))
            s.push(("uminfo", tp))
            caps(s, tp, ((1 << l) - 1,))
            for block in basis_forms(tp):
                s.push(("usub_multi", block))
                s.push(("reflect", tp, block))
        for (u, _), (z, _) in combinations(pls, 2):
            s.push(("usub", lift(u), lift(z)))
        for w, v in pls:
            W = lift(w)
            V = lv(v)
            for k, b in hyperplanes(w):
                K = lift(k)
                s.branch(("anycyc", W, V, K))
                for shift in (0, b):
                    for tag in ("ucond", "urevcond"):
                        s.push((tag, W, V, K, lv(shift)))
            if 1 not in tp:
                wc = join(W, 1)
                s.push(("ucond", wc, V, W, 0))
                s.push(("urevcond", wc, V, W, 0))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", default="r3_static.json")
    ap.add_argument("--form", default="active")
    ap.add_argument("--limit", type=int, default=5)
    ap.add_argument("--count", type=int, default=3)
    ap.add_argument("--output", required=True)
    a = ap.parse_args()
    d = json.loads(Path(a.seed).read_text())
    c = F(d["c"])
    curve = [tuple(map(F, a)) for a in d["curve"]]
    s = old.Search.empty("inner")
    names = old.stored_names(str(ROOT / "r2_weights.json"), "inner") + [
        freeze(n) for n in json.loads(Path("r3_static_menu.json").read_text())["inner"]
    ]
    for n in names:
        register(s, n)
    for n in names:
        if n[0] == "usub":
            for w in (*n[1:], space(n[1] + n[2])):
                caps(s, w)
        if n[0] in ("ucyc", "anycyc", "ucond", "urevcond", "reflect"):
            caps(s, n[1])
    if a.form == "sums":
        fs = [((), (1 << i) - 1) for i in range(1, a.limit + 1)]
    elif a.form == "series":
        fs = [
            (space(tuple(1 ^ (1 << j) for j in range(1, i))), 1)
            for i in range(1, a.limit + 1)
        ]
    else:
        fs = chosen(s, "inner", a.limit)
    for f in fs:
        star(s, f, a.count)
    ns = set()
    curve = [
        curve[i]
        for i in sorted(set(np.linspace(0, len(curve) - 1, 12).round().astype(int)))
    ]
    p = StaticSolver(s, float(c), np.asarray(curve, float))
    print("lp", len(p.rows), len(p.idx), flush=True)
    for t in (0.3, 0.7, 0.95, 0.999, 0.1, 0.5, 0.85):
        val, ab, sol = p.solve(t, 1 - t)
        for i, z in enumerate(sol.row_dual[:-2]):
            if z >= -1e-8:
                continue
            n = p.rows[p.active[i]][0]
            ns.add(n[:-1] if n[0] in BRANCH else n)
        Path(a.output).write_text(
            json.dumps({"inner": sorted(ns, key=repr)}, separators=(",", ":"))
        )
        print(t, val, ab, len(ns), flush=True)
