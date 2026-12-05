"""Numerically solve the coupled KL-specific diagonal and cyclic profile."""

from r3_search import *
from r2_search import freeze
from math import ceil
import argparse


def menus():
    s = old.Search.empty("kl")
    i = old.Search.empty("inner")
    saved = json.load(open("r3_special_menu.json"))
    for model in (s, i):
        for n in saved[model.mode]:
            register(model, freeze(n))
    return s, i


def solve(args):
    O, I = menus()
    data = json.load(open("r3_profile_certified_input.json"))
    c = F(args.cap)
    allcurve = [tuple(map(F, a)) for a in data["curve"]]
    curve = [
        allcurve[j]
        for j in sorted(
            set(np.linspace(0, len(allcurve) - 1, args.points).round().astype(int))
        )
    ]
    rays = [float(b / a) for a, b in curve]
    x = np.array([float(c)] + [float(a) for a, b in curve])
    for step in range(8):
        ps = [
            StaticSolver(s, float(c), np.asarray(curve, float), 5.0881) for s in (O, I)
        ]
        grad = []
        values = []
        for j in range(len(curve) + 1):
            p = ps[int(j > 0)]
            norm = p.s.m.primary() if not j else lin((1, xx), (rays[j - 1], ss))
            v, _, sol = p.solve(norm)
            values.append(v)
            yy = sol.col_value
            g = np.zeros(len(x))

            def ev(r):
                return sum(float(z) * yy[p.idx[k]] for k, z in r.items())

            br = {n: (dx, ds) for n, b, dx, ds in p.s.brs}
            iv = {n: r for n, b, r in p.s.invs}
            for h, z in enumerate(sol.row_dual[:-1]):
                if z >= -1e-8:
                    continue
                n = p.rows[p.active[h]][0]
                if n[0] in BRANCH:
                    q = n[-1]
                    dx, ds = br[n[:-1]]
                    g[1 + q] -= z * (ev(dx) + rays[q] * ev(ds))
                elif n[0] in INVERSE and n[0] != "general":
                    g[0] -= z * ev(iv[n])
            grad.append(g)
        r = max(np.array(values) / x)
        print(step, float(c), values[0], r, flush=True)
        if r < 1 - 1e-8:
            Path(args.output).write_text(
                json.dumps(dict(c=str(c), curve=[[str(a), str(b)] for a, b in curve]))
            )
        if np.max(abs(np.array(values) / x - 1)) < 0.000055 and r < 1:
            break
        x += np.linalg.lstsq(
            np.eye(len(x)) - np.array(grad),
            np.array(values) * (1 + 0.000025) - x,
            rcond=1e-9,
        )[0]
        grid = lambda y: F(ceil(y * 10**7), 10**7)
        c = grid(x[0])
        curve = [(grid(v), grid(v * r)) for v, r in zip(x[1:], rays)]
        x = np.array([float(c)] + [float(a) for a, b in curve])


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--points", type=int, default=32)
    ap.add_argument("--cap", default="4.432")
    ap.add_argument("--output", default="r3_special_profile.json")
    solve(ap.parse_args())
