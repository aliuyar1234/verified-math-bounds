"""Accelerate simultaneous cyclic contraction using dual derivatives in ray coordinates."""

import argparse
import json
from pathlib import Path
from math import ceil
import numpy as np
from r3_search import *
from r2_search import freeze

if os.environ.get("R3_STATIC"):
    Solver = StaticSolver


def pool(s, mode, path):
    for n in old.stored_names(str(path), mode):
        register(s, n)


def active(solver, norm, second=None):
    val, slopes, sol = solver.solve(norm, second)
    support = [
        (solver.names[k], -w)
        for k, w in enumerate(sol.row_dual[: -solver.extra])
        if w < -1e-8
    ]
    return val, slopes, np.array(sol.col_value), support


def sparse(args):
    O, I = [old.Search.empty(mode) for mode in ("outer", "inner")]
    geometries = args.pool or str(ROOT / "r2_weights.json")
    for s in (O, I):
        pool(s, s.mode, geometries)
        if args.more:
            for n in json.loads(Path(args.more).read_text())[s.mode]:
                register(s, freeze(n))
        for n, b in s.base.copy():
            if n[0] in ("cond", "revcond"):
                w, v = n[1:3]
                for z in (0, *w):
                    s.push(("direct", (w, v), v ^ z))
            if n[0] in ("usub", "reflect"):
                for w in n[1:2] if n[0] == "reflect" else n[1:]:
                    if w and 1 not in w:
                        s.push(("uminfo", w))
                        for blocks in basis_forms(w):
                            s.push(("usub_multi", blocks))
        print(s.mode, len(s.base), len(s.invs), len(s.brs), flush=True)
    seed = json.loads(Path(args.seed).read_text())
    c = F(seed["c"])
    curve = [tuple(map(F, p)) for p in seed["curve"]]
    scale = 10**9

    def grid(x):
        return F(ceil(x * scale), scale)

    if args.dense:
        p = Solver(I, c, curve)
        pairs = curve.copy()
        for t in np.unique(
            np.r_[
                np.linspace(0.025, 0.975, 60),
                1 - 1 / np.geomspace(40, 1e6, 30),
                np.geomspace(0.0001, 0.02, 8),
            ]
        ):
            _, (a, b), _ = p.solve(t, 1 - t)
            if a > 0 and b > 0 and b < 550:
                pairs.append((grid(a * 1.0001), grid(b * 1.0001)))
        curve = old.hull(pairs)
        # Keep the original tail direction as well as requested high-b rays.
        for b in [100, 160, 250, 350]:
            a = float(curve[0][0])
            if b > float(curve[0][1]):
                curve.insert(
                    0, (grid(max(1.005, 1 + (a - 1) * float(curve[0][1]) / b)), F(b))
                )
        print("rays", len(curve), flush=True)
    rays = [(1, float(b / a)) for a, b in curve]
    x = np.array([float(c)] + [float(a) for a, b in curve])
    for step in range(args.steps):
        o = Solver(O, c, curve)
        p = Solver(I, c, curve)
        gradient = []
        values = []
        maxfrac = 0
        rowsets = [set(), set()]
        for i in range(len(curve) + 1):
            sm, idx = (o, 0) if not i else (p, 1)
            norm = (
                sm.s.m.primary()
                if not i
                else lin((rays[i - 1][0], xx), (rays[i - 1][1], ss))
            )
            v, _, y, support = active(sm, norm)
            values.append(v)
            g = np.zeros(len(x))

            def evaluate(r):
                return sum(float(a) * y[sm.idx[k]] for k, a in r.items())

            br = {n: (dx, ds) for n, b, dx, ds in sm.br}
            inv = {n: d for n, b, d in sm.s.invs}
            for n, w in support:
                if n[0] in BRANCH:
                    j = n[-1]
                    dx, ds = br[n[:-1]]
                    g[1 + j] += w * (evaluate(dx) + rays[j][1] * evaluate(ds))
                    rowsets[idx].add(n[:-1])
                else:
                    if n[0] in INVERSE:
                        if n not in inv:
                            inv[n] = diff(
                                sm.s.m.row(n, F(1), curve, F(1)),
                                sm.s.m.row(n, F(0), curve, F(0)),
                            )
                        g[0] += w * evaluate(inv[n])
                    rowsets[idx].add(n)
            gradient.append(g)
            maxfrac = max(maxfrac, v / x[i])
        if args.save_pool:
            dest = Path(args.save_pool)
            prev = json.loads(dest.read_text()) if dest.exists() else {}
            for mode, z in zip(("outer", "inner"), rowsets):
                z.update(freeze(n) for n in prev.get(mode, []))
                prev[mode] = sorted(z, key=repr)
            dest.write_text(json.dumps(prev, separators=(",", ":")))
        if maxfrac < 1 - 1e-8:
            Path(args.output).write_text(
                json.dumps(dict(c=str(c), curve=[[str(a), str(b)] for a, b in curve]))
            )
        print(
            step,
            "c",
            float(c),
            "output",
            values[0],
            "max",
            maxfrac,
            "middle",
            [
                (round(float(a), 4), round(float(b), 4))
                for a, b in curve
                if 3.9 < float(a) < 4.1
            ],
            flush=True,
        )
        if maxfrac < 1 and np.max(np.abs(np.array(values) / x - 1)) < 2 * args.margin:
            break
        delta = np.linalg.lstsq(
            np.eye(len(x)) - np.array(gradient),
            np.array(values) * (1 + args.margin) - x,
            rcond=1e-9,
        )[0]
        if np.max(abs(delta) / x) > 0.3:
            delta *= 0.3 / np.max(abs(delta) / x)
        x += delta
        c = grid(x[0])
        curve = [(grid(v), grid(v * r[1])) for v, r in zip(x[1:], rays)]
        x = np.array([float(c)] + [float(a) for a, b in curve])
        Path(args.output + ".iter").write_text(
            json.dumps(dict(c=str(c), curve=[[str(a), str(b)] for a, b in curve]))
        )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", default=str(ROOT / "r2_weights.json"))
    ap.add_argument("--pool")
    ap.add_argument("--more")
    ap.add_argument("--output", default="r3_sparse.json")
    ap.add_argument("--dense", action="store_true")
    ap.add_argument("--save-pool")
    ap.add_argument("--steps", type=int, default=10)
    ap.add_argument("--margin", type=float, default=0.000025)
    sparse(ap.parse_args())
