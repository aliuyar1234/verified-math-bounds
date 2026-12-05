"""Price every hyperplane reflection after product symmetrization."""

from bootstrap import *
from r3_cert import hyperplanes


def symmetric_menu(s, data, names):
    m = s.m
    seen = {}

    def track(w):
        w = space(tuple(w))
        if not w:
            return
        ii = tuple(indices(supp(w)))
        cnt = len(ii)
        if cnt > 48:
            return
        k = code_key(w, m.colors)
        if k not in seen:
            seen[k] = space(tuple(remap(r, ii) for r in w))

    def grab(orig, un):
        def observe(w):
            track(tuple(r >> 1 for r in w) if un else w)
            return orig(w)

        return observe

    H, U = m.H, m.U
    m.H, m.U = grab(H, False), grab(U, True)
    make(s, names, F(4), [(1, 1)] * 82, F(5))
    m.H, m.U = H, U
    fs = flags_for(m, data, "outer")
    for f in fs:
        w, v = f
        for z in [w, join(w, v)]:
            track(z)
    print("observed", len(seen), flush=True)
    for w in seen.values():
        ps = tuple(x << 1 for x in w)
        if len(w) <= 6:
            masks = range(1, 1 << len(w))
        else:
            masks = set(1 << j for j in range(len(w)))
            masks.update(
                [(1 << len(w)) - 1, *[(1 << k) - 1 for k in (2, 3, len(w) // 2)]]
            )
        for mask in masks:
            other = space(tuple(t ^ ((mask >> j) & 1) for j, t in enumerate(ps)))
            s.push(("usub", ps, other))
            # Every one-dimensional refinement admits a cyclic triple with C.
            K = intersection(ps, other)
            v = next(r for r in ps if reduce(r, K))
            Q = join(K, 1)
            s.branch(("anycyc", Q, v, K))
            s.branch(("anycyc", ps, 1, K))
            for tag in ("ucond", "urevcond"):
                s.push((tag, Q, v, K, 0))
                s.push((tag, ps, 1, K, 0))
        if len(w) <= 6:
            hs = list(hyperplanes(ps))
            for (p, _), (q, _) in combinations(hs, 2):
                s.push(("usub", p, q))
        for blocks in basis_forms(ps):
            if len(blocks) <= 33:
                s.push(("usub_multi", blocks))
        for i in list(indices(supp(w)))[:6]:
            v = 1 << (i + 1)
            k = intersection(
                ps, tuple(1 << (j + 1) for j in indices(supp(w)) if j != i)
            )
            if len(k) < len(ps):
                # Full observation of one fresh raw coordinate, versus a code.
                s.push(("usub", ps, join(k, v)))
                s.push(("usub", ps, (v,)))
        s.push(("drop", ps))
        # Monotonicity of information, including comparison to all observations.
        full = space(tuple(1 << (i + 1) for i in indices(supp(w))))
        s.push(("usub", full, join(ps, 1)))
        s.push(("usub_multi", tuple((r,) for r in full))) if len(full) <= 33 else None
    for f in fs:
        w, v = f
        bare = tuple(t << 1 for t in w)
        vw = v << 1
        high = join(bare, 1)
        for tag in ("ucond", "urevcond"):
            s.push((tag, high, vw, bare, 0))
        s.branch(("anycyc", high, vw, bare))
        s.branch(("anycyc", join(bare, vw), 1, bare))


def main(a):
    d = json.load(open(ROOT / "r3_weights.json"))
    prof = json.load(open(HERE / "profile.json"))
    curve = [tuple(map(F, t)) for t in prof["curve"]]
    c = F(prof["c"])
    sel = sorted(set([*range(0, len(curve), 7), 60, 81]))
    s = old.Search.empty("inner")
    names = get_menu(d, "inner", [HERE / "support.json"])
    symmetric_menu(s, d, names)
    print("menu", len(s.base), len(s.invs), len(s.brs), flush=True)
    p = StaticSolver(s, float(c), np.asarray([curve[i] for i in sel], float))
    chosen = set()
    for t in [0.005, 0.04, 0.16, 0.3, 0.5, 0.7, 0.88, 0.95, 0.99, 0.999, 0.99999] + [
        1 / 3
    ]:
        v, _, sol = p.solve(t, 1 - t)
        for i, z in enumerate(sol.row_dual[: -p.extra]):
            if z >= -1e-10:
                continue
            n = p.rows[p.active[i]][0]
            chosen.add(n[:-1] if n[0] in BRANCH else n)
        print("direction", t, v, len(chosen), flush=True)
        (HERE / a.output).write_text(
            json.dumps({"inner": sorted(chosen, key=repr)}, separators=(",", ":"))
        )


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--output", default="flips.json")
    main(a.parse_args())
