"""Contract all directions with a simultaneous numerical Newton update."""

from search import *
from math import ceil


def get_menu(data, mode, menus):
    names = set()
    for e in data["identities"]:
        if e["mode"] != mode or e["id"].startswith("klbranch"):
            continue
        for n, _ in e["weights"]:
            n = freeze(n)
            names.add(n[:-1] if n[0] in BRANCH else n)
    for path in menus:
        d = json.loads(Path(path).read_text())
        names.update(map(freeze, d.get(mode, [])))
    return names


def run_opt(a):
    data = json.loads((ROOT / "r3_weights.json").read_text())
    O, I = [old.Search.empty(k) for k in ("outer", "inner")]
    for s in (O, I):
        names = get_menu(data, s.mode, a.menu)
        for n in sorted(names, key=repr):
            register(s, n)
        if s.mode == "inner":
            s.push(("x",))
            s.push(("s",))
    src = json.loads(Path(a.seed).read_text()) if a.seed else data
    curve = [tuple(map(F, z)) for z in src["curve"]]
    c = F(src["c"])
    rays = np.array([float(b / a) for a, b in curve])
    x = np.array([float(c)] + [float(a) for a, b in curve])
    opts = [O, I]
    for step in range(12):
        grad = []
        vals = []
        used = [set(), set()]
        for mode, s in enumerate(opts):
            p = StaticSolver(s, float(c), np.asarray(curve, float))
            inv = {n: d for n, b, d in s.invs}
            br = {n: (dx, ds) for n, b, dx, ds in s.brs}
            for j in range(1) if not mode else range(1, len(curve) + 1):
                norm = s.m.primary() if not j else lin((1, xx), (rays[j - 1], ss))
                v, _, sol = p.solve(norm)
                vals.append(v)
                g = np.zeros(len(x))
                y = sol.col_value

                def ev(r):
                    return sum(float(v) * y[p.idx[k]] for k, v in r.items())

                for h, z in enumerate(sol.row_dual[: -p.extra]):
                    if z >= -1e-10:
                        continue
                    n = p.rows[p.active[h]][0]
                    if n[0] in BRANCH:
                        k = n[-1]
                        dx, ds = br[n[:-1]]
                        g[k + 1] -= z * (ev(dx) + rays[k] * ev(ds))
                        used[mode].add(n[:-1])
                    else:
                        used[mode].add(n)
                        if n[0] in INVERSE:
                            g[0] -= z * ev(inv[n])
                grad.append(g)
        ratio = np.array(vals) / x
        print(
            step,
            "c",
            float(c),
            "outer",
            vals[0],
            "ratio",
            max(ratio),
            "geoms",
            list(map(len, used)),
            flush=True,
        )
        if max(ratio) < 1 - 1.0e-9:
            (HERE / a.output).write_text(
                json.dumps(dict(c=str(c), curve=[[str(a), str(b)] for a, b in curve]))
            )
            (HERE / a.support).write_text(
                json.dumps(
                    {s.mode: sorted(u, key=repr) for s, u in zip(opts, used)},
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
    a.add_argument("--menu", nargs="*", default=[])
    a.add_argument("--seed")
    a.add_argument("--output", default="profile.json")
    a.add_argument("--support", default="support.json")
    a.add_argument("--margin", type=float, default=0.000025)
    run_opt(a.parse_args())
