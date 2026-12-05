"""Price a universal KL outer step together with its own cyclic comparisons."""

from bootstrap import *


def main(a):
    prev = json.load(open(ROOT / "r3_weights.json"))
    src = json.load(open(a.seed))
    curve = [tuple(map(F, p)) for p in src["curve"]]
    if a.points < len(curve):
        curve = [
            curve[j]
            for j in np.unique(
                np.linspace(0, len(curve) - 1, a.points).round().astype(int)
            )
        ]
    c = F(a.cap)
    gen = F(a.general)
    s = old.Search.empty("kl")
    i = old.Search.empty("inner")
    ns = collect(
        prev,
        "kl",
        [
            HERE / "outer.json",
            HERE / "kl.json",
            HERE / "polar_kl.json",
            *map(Path, a.menu),
        ],
    )
    ns = {
        (n[0][7:], *n[1:]) if n[0].startswith("klself_") else n
        for n in ns
        if n[0] != "klplus"
    }
    for n in sorted(ns, key=repr):
        register(s, n)
    ns = get_menu(prev, "inner", [HERE / "sym_support.json", *map(Path, a.menu)])
    for n in sorted(ns, key=repr):
        register(i, n)
    rays = np.array([float(b / a) for a, b in curve])
    x = np.array([float(c)] + [float(a) for a, b in curve])
    for step in range(10):
        vals = []
        grad = []
        used = [set(), set()]
        for t, model in enumerate((s, i)):
            p = StaticSolver(model, float(c), np.asarray(curve, float), float(gen))
            iv = {n: d for n, b, d in model.invs}
            br = {n: (dx, ds) for n, b, dx, ds in model.brs}
            for j in range(1, len(curve) + 1) if t else range(1):
                norm = model.m.primary() if not j else lin((1, xx), (rays[j - 1], ss))
                v, _, sol = p.solve(norm)
                vals.append(v)
                g = np.zeros(len(x))
                y = sol.col_value

                def ev(r):
                    return sum(float(z) * y[p.idx[k]] for k, z in r.items())

                for h, z in enumerate(sol.row_dual[: -p.extra]):
                    if z >= -1e-10:
                        continue
                    n = p.rows[p.active[h]][0]
                    if n[0] in BRANCH:
                        k = n[-1]
                        dx, ds = br[n[:-1]]
                        g[k + 1] -= z * (ev(dx) + rays[k] * ev(ds))
                        used[t].add(n[:-1])
                    else:
                        used[t].add(n)
                        if n[0] in INVERSE and n[0] != "general":
                            g[0] -= z * ev(iv[n])
                grad.append(g)
        ratio = np.array(vals) / x
        print(step, "cap", float(c), "out", vals[0], "ratio", max(ratio), flush=True)
        if max(ratio) < 1 - 1.0e-9:
            (HERE / a.output).write_text(
                json.dumps(dict(c=str(c), curve=[[str(a), str(b)] for a, b in curve]))
            )
            (HERE / a.support).write_text(
                json.dumps(
                    {mod.mode: sorted(u, key=repr) for mod, u in zip((s, i), used)},
                    separators=(",", ":"),
                )
            )
        if max(ratio) < 1 and max(abs(ratio - 1)) < 0.00006:
            break
        change = np.linalg.lstsq(
            np.eye(len(x)) - np.array(grad),
            np.array(vals) * (1 + a.margin) - x,
            rcond=1e-9,
        )[0]
        if max(abs(change) / x) > 0.25:
            change *= 0.25 / max(abs(change) / x)
        x += change
        up = lambda u: F(ceil(u * 10**7), 10**7)
        c = up(x[0])
        curve = [(up(z), up(z * r)) for z, r in zip(x[1:], rays)]
        x = np.array([float(c)] + [float(a) for a, b in curve])


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--seed", default=str(HERE / "sym_profile.json"))
    a.add_argument("--cap", default="4.4")
    a.add_argument("--points", type=int, default=44)
    a.add_argument("--general", default="5.0881")
    a.add_argument("--menu", nargs="*", default=[])
    a.add_argument("--margin", type=float, default=0.000025)
    a.add_argument("--output", default="klprofile.json")
    a.add_argument("--support", default="klsupport.json")
    main(a.parse_args())
