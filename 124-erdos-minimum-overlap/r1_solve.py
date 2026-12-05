# /// script
# requires-python = ">=3.11"
# dependencies = ["cvxpy>=1.6", "clarabel", "numpy", "scipy", "threadpoolctl"]
# ///
"""Propose continuous dual witnesses. Only r1_verify.py decides validity."""

import os

for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"
import argparse
import json
from pathlib import Path
import numpy as np
import cvxpy as cp
from threadpoolctl import threadpool_limits

HERE = Path(__file__).resolve().parent
DIGITS = 10**10


class Search:
    def __init__(self, K=14, N=260, step=0.5, branch=(1,), cap=True, extra=()):
        """Finite quadrature only for witness discovery."""
        self.v = np.unique(np.r_[np.arange(1, K + 1) * step, branch, extra])
        w = np.pi * self.v
        self.branch = list(branch)
        self.N = N
        self.cap = cap
        x = self.x = -2 + (np.arange(2 * N) + 0.5) * 2 / N
        t = self.t = -1 + (np.arange(N) + 0.5) * 2 / N
        dx = 2 / N
        self.dx = dx
        cx, sx = np.cos(np.outer(w, x)), np.sin(np.outer(w, x))
        ct, st = np.cos(np.outer(w, t)), np.sin(np.outer(w, t))
        s = 2 * np.sinc(self.v)
        m, f = cp.Variable(2 * N), cp.Variable(N)
        self.f = f
        self.M = m
        z = cp.Variable()
        C, S = cp.Variable(len(w)), cp.Variable(len(w))
        self.C, self.S = C, S
        h = self.h = cp.Variable()
        lower, upper = (
            cp.Parameter(1 + 2 * len(branch)),
            cp.Parameter(1 + 2 * len(branch)),
        )
        self.lower, self.upper = lower, upper
        sqsum, sqprod = cp.Parameter(lower.size), cp.Parameter(lower.size)
        self.sqsum, self.sqprod = sqsum, sqprod
        cons = [m >= 0, m <= z, f >= 0, f <= 1]
        if cap:
            cons += [m <= 2 - abs(x)]

        def add(expr):
            cons.append(expr)
            return expr

        self.a = add(1 - dx * cp.sum(m) == 0)
        self.e = add(1 - dx * cp.sum(f) == 0)
        self.b = add(-dx * (x @ m + 2 * t @ f) == 0)
        self.lh = add(h - dx * x @ m == 0)
        slack = cp.Variable(nonneg=True)
        self.g = add(dx * x**2 @ m - 2 / 3 - (sqsum[0] * h - sqprod[0]) / 2 <= slack)
        self.mus = add(
            dx * cx @ m - cp.multiply(s, C) + cp.square(C) + cp.square(S) <= 0
        )
        self.nus = add(-dx * sx @ m - cp.multiply(s, S) == 0)
        add(C == dx * ct @ f)
        add(S == dx * st @ f)
        self.taus = []
        params = [h]
        for j, k in enumerate(branch):
            i = list(self.v).index(k)
            p = 1 + 2 * j
            params.extend([C[i], S[i]])
            self.taus.append(
                add(
                    -dx * cx[i] @ m
                    + (s[i] - sqsum[p]) * C[i]
                    - sqsum[p + 1] * S[i]
                    + sqprod[p]
                    + sqprod[p + 1]
                    <= slack
                )
            )
        vparam = cp.hstack(params)
        # Keep every proposal bounded even on boxes containing no feasible f.
        # Its penalty is only a solver convenience. Verifier uses arbitrary multipliers.
        self.lo = lower - vparam <= slack
        self.hi = vparam - upper <= slack
        cons.extend([self.lo, self.hi])
        self.prob = cp.Problem(cp.Minimize(z + 2 * slack), cons)

    def solve(self, box):
        b = np.asarray(box, dtype=float)
        self.lower.value, self.upper.value = b.T
        self.sqsum.value = b.sum(axis=1)
        self.sqprod.value = b.prod(axis=1)
        try:
            self.prob.solve(
                solver="CLARABEL",
                tol_gap_abs=3e-9,
                tol_gap_rel=3e-9,
                tol_feas=1e-10,
                max_iter=150,
            )
        except cp.SolverError:
            self.prob.solve(
                solver="CLARABEL", max_iter=250, tol_gap_abs=3e-7, tol_gap_rel=3e-7
            )
        if self.prob.value is None or not np.isfinite(self.prob.value):
            return None
        val = lambda q: q.dual_value
        mu = np.maximum(0, val(self.mus))
        nu = val(self.nus)
        tau = np.maximum(0, [val(t) for t in self.taus])
        g = max(0, val(self.g))
        # Moving linear terms to the integrands leaves the concave box polynomial.
        lam = val(self.lo) - val(self.hi)
        lam[0] += g * self.sqsum.value[0] / 2
        for j, r in enumerate(tau):
            lam[1 + 2 * j : 3 + 2 * j] += r * self.sqsum.value[1 + 2 * j : 3 + 2 * j]
        # At a Fourier SOC, the primal C,S determine the affine tangent.
        cc = self.C.value
        ss = self.S.value
        encode = lambda a: np.rint(np.asarray(a) * DIGITS).astype(np.int64).tolist()
        return dict(
            a=encode(val(self.a)),
            e=encode(val(self.e)),
            b=encode(val(self.b)),
            g=encode(g),
            lam=encode(lam),
            tau=encode(tau),
            v=encode(self.v),
            mu=encode(mu),
            nu=encode(nu),
            cc=encode(cc),
            ss=encode(ss),
        )


def evaluate(row, box, branch, target, N=6000):
    """Fast heuristic for choosing which boxes to split."""
    d = {k: np.asarray(v) / DIGITS for k, v in row.items()}
    w = np.pi * d["v"]
    s = 2 * np.sinc(d["v"])
    x = -2 + (np.arange(N) + 0.5) * 4 / N
    t = x / 2
    mc = -d["mu"].copy()
    fc = d["mu"] * (s - 2 * d["cc"])
    fs = d["nu"] * s - 2 * d["mu"] * d["ss"]
    for j, k in enumerate(branch):
        i = list(d["v"]).index(k)
        mc[i] += d["tau"][j]
        fc[i] += d["lam"][1 + 2 * j]
        fs[i] += d["lam"][2 + 2 * j]
    phi = (
        d["a"]
        + (d["b"] + d["lam"][0]) * x
        - d["g"] * x * x
        + mc @ np.cos(np.outer(w, x))
        + d["nu"] @ np.sin(np.outer(w, x))
    )
    psi = (
        d["e"]
        + 2 * d["b"] * t
        + fc @ np.cos(np.outer(w, t))
        + fs @ np.sin(np.outer(w, t))
    )
    q = d["a"] + d["e"] - 2 * d["g"] / 3 - d["mu"] @ (d["cc"] ** 2 + d["ss"] ** 2)
    B = np.asarray(box)
    q += np.min(
        d["lam"][:, None] * B
        - np.r_[d["g"] / 2, np.repeat(d["tau"], 2)][:, None] * B**2,
        axis=1,
    ).sum()
    return (
        q
        - 2 * np.maximum(psi, 0).mean()
        - 4 * (np.maximum(phi, 0) * np.minimum(target, 2 - abs(x))).mean()
    )


def build(target, modes, cells, step, branch, out):
    import warnings
    from fractions import Fraction as F
    from time import monotonic

    warnings.filterwarnings("ignore", message="Solution may be inaccurate")
    start = monotonic()
    root = [(F(0), F(1))] + [
        (F(0) if j == 0 else F(-1), F(1)) for j in range(2 * len(branch))
    ]
    pool = []
    cache = []
    models = {}
    splits = 0

    def score(row, box):
        b = np.asarray(box, dtype=float)
        d = {k: np.asarray(row[k]) / DIGITS for k in ("g", "tau", "lam")}
        return np.min(
            d["lam"][:, None] * b
            - np.r_[d["g"] / 2, np.repeat(d["tau"], 2)][:, None] * b * b,
            axis=1,
        ).sum()

    def visit(box, depth):
        nonlocal splits
        b = np.asarray(box, dtype=float)
        for i in reversed(range(len(pool))):
            if cache[i] + score(pool[i], box) > 2e-7:
                return i
        for k, n, st in [(10, 100, 0.5), (modes, cells, step)]:
            if (k, n, st) not in models:
                models[k, n, st] = Search(k, n, st, branch)
            m = models[k, n, st]
            row = m.solve(b)
            if row is None:
                continue
            margin = evaluate(row, b, branch, target, N=8000)
            if margin > 2.5e-7:
                i = len(pool)
                pool.append(row)
                cache.append(margin - score(row, box))
                if i % 20 == 0:
                    print(
                        "solutions",
                        i + 1,
                        "splits",
                        splits,
                        "seconds",
                        round(monotonic() - start, 1),
                        flush=True,
                    )
                return i
            if (b[:, 1] - b[:, 0]).max() > 0.09 and k == 10:
                break
        if depth >= 60 or max(b[:, 1] - b[:, 0]) < 0.00015:
            raise RuntimeError(f"unresolved box {b.tolist()} margin {margin}")
        # A secant of y^2 loses (y-lo)(hi-y); split the worst coordinate.
        x0 = np.array(
            [m.h.value]
            + [
                z
                for j in branch
                for z in (m.C.value[list(m.v).index(j)], m.S.value[list(m.v).index(j)])
            ]
        )
        widths = b[:, 1] - b[:, 0]
        xc = np.clip(x0, b[:, 0], b[:, 1])
        loss = (xc - b[:, 0]) * (b[:, 1] - xc)
        loss[0] *= 0.65
        axis = int(np.argmax(loss + 0.003 * widths**2))
        lo, hi = box[axis]
        cut = (lo + hi) / 2
        splits += 1
        left = box.copy()
        right = box.copy()
        left[axis] = (lo, cut)
        right[axis] = (cut, hi)
        return [axis, visit(left, depth + 1), visit(right, depth + 1)]

    tree = visit(root, 0)
    data = dict(
        format=1,
        target=round(DIGITS * target),
        scale=DIGITS,
        branch=branch,
        tree=tree,
        rows=pool,
        record_target="0.380635951008454",
    )
    Path(out).write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print(
        "done",
        len(pool),
        "rows",
        splits + 1,
        "leaves",
        round(monotonic() - start, 2),
        "seconds",
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--build", action="store_true")
    p.add_argument("--out", default=str(HERE / "r1_certificate.json"))
    p.add_argument("--modes", type=int, default=38)
    p.add_argument("--cells", type=int, default=280)
    p.add_argument("--step", type=float, default=0.5)
    p.add_argument("--target", type=float, default=0.380600)
    p.add_argument("--point", default="0,.39,0")
    p.add_argument("--branch", default="1")
    args = p.parse_args()
    branch = [int(v) for v in args.branch.split(",")]
    point = [float(v) for v in args.point.split(",")]
    with threadpool_limits(1):
        if args.build:
            build(args.target, args.modes, args.cells, args.step, branch, args.out)
            raise SystemExit(0)
        m = Search(args.modes, args.cells, args.step, branch)
        box = np.c_[point, point]
        row = m.solve(box)
        if row:
            print(
                m.prob.value,
                evaluate(row, box, branch, args.target),
                row["lam"],
                m.C.value,
                m.S.value,
            )
