"""Sparse discovery of exact binary-copy certificates. Only discovery uses HiGHS."""

import argparse
import os
import json
from itertools import combinations
from math import ceil
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
import highspy
import r2_search as old
from r3_cert import (
    Diagram,
    F,
    ROOT,
    add,
    code_key,
    decode_f,
    diff,
    flag,
    goal,
    hyperplanes,
    indices,
    intersection,
    join,
    lin,
    parts,
    reduce,
    remap,
    shifted,
    space,
    ss,
    supp,
    times,
    vectors,
    xx,
)
from r1_cert import recover_dual

old.Diagram = Diagram
BRANCH = {"cyc", "ucyc", "anycyc", "pcyc", "rotate", "proxycyc"}
INVERSE = {"match", "mix", "ensemble", "general", "pmix", "pmatch", "proxymatch"}


def register(s, n):
    if n[0] in BRANCH:
        s.branch(n)
    elif n[0] in INVERSE:
        s.inverse(n)
    else:
        s.push(n)


def compress(f):
    w, v = flag(*f)
    ii = tuple(indices(supp(w) | v))
    return space(tuple(remap(x, ii) for x in w)), remap(v, ii)


def basis_forms(w):
    yield tuple((v,) for v in w)
    if len(w) > 1:
        yield tuple((v ^ w[-1],) for v in w[:-1]) + ((w[-1],),)
        yield tuple((v ^ w[0],) for v in w[1:]) + ((w[0],),)
    comp = parts(w)
    if len(comp) > 1:
        yield tuple(tuple(r for r in w if r & b) for b in comp)


def grow(s, mode, size):
    ids = set()
    us = set()
    ordinary = set()

    def state(w, v):
        w, v = flag(w, v)
        k = code_key(space(tuple(t << 1 for t in w) + ((v << 1 | 1),)), s.m.special)
        if k in ids:
            return
        ids.add(k)
        f = (w, v)
        for z in vectors(w) if len(w) <= 4 else (0, *w):
            s.push(("direct", f, z ^ v))
        s.inverse(("match", f, f))

    for n in old.stored_names(str(ROOT / "r2_weights.json"), mode):
        register(s, n)
        tag = n[0]
        if tag in ("match", "mix", "conv", "revconv", "bridge"):
            for z in n[1:3]:
                state(*z)
        if tag in ("cyc", "cond", "revcond"):
            state(n[1], n[2])
        if tag == "usub":
            us.update(n[1:])
        if tag in ("anycyc", "ucyc", "ucond", "urevcond"):
            us.update((n[1], join(n[1], n[2]), n[3]))
        if tag == "sub":
            ordinary.update(n[1:])
    for w in us:
        if w and 1 not in w:
            s.push(("uminfo", w))
            for blocks in basis_forms(w):
                s.push(("usub_multi", blocks))
                s.push(("reflect", w, blocks))
    for k in range(2, size + 1):
        a, b = ((1 << k) - 1), 1 << k
        even = space(tuple(1 ^ (1 << j) for j in range(1, k)))
        state((), a)
        state(even, 1)
        if mode == "inner":
            w = space(tuple(1 << (j + 1) for j in range(k)))
            s.push(("reflect", w, tuple((r,) for r in w)))
            s.push(("drop", tuple(r << 1 for r in even)))
        # Every cut of a k-copy repetition or parity block generates an
        # exact two-dimensional conditional quotient of the original inputs.
        splits = {1, k // 2, k - 1}
        if k <= 12:
            splits.update(range(1, k))
        for j in sorted(splits):
            i = (1 << j) - 1
            rest = a ^ i
            p = space(tuple(1 ^ (1 << u) for u in range(1, j)))
            q = space(tuple((1 << j) ^ (1 << u) for u in range(j + 1, k)))
            for base, left, right in [((), i, rest), (space(p + q), 1, 1 << j)]:
                t = join(base, left, right)
                for c, d in ((left, right), (right, left), (left ^ right, left)):
                    w = join(base, c)
                    f = flag(w, d)
                    state(*f)
                    s.branch(("cyc", w, d, base))
                    for shift in (0, c):
                        for tag in ("cond", "revcond"):
                            s.push((tag, w, d, base, shift))
                    s.push(("sub", join(base, d), join(base, c ^ d)))
                fg = ((p, 1), (q, 1 << j)) if base else (((), left), ((), right))
                for f, g in (fg, fg[::-1]):
                    for tag in ("conv", "revconv"):
                        s.push((tag, f, g))
                    s.inverse(("mix", f, g, "1/2"))
        if mode != "inner":
            continue
        # Exhaust the three-dimensional spaces spanned by the common label,
        # one fresh copy, and a long parity (and a balanced split).
        for j in {1, k // 2}:
            x = (1 << j) - 1
            y = a ^ x
            maps = (1, x << 1, y << 1)

            def lv(v):
                return sum(maps[i] for i in indices(v))

            for t0 in SMALL:
                t = space(tuple(lv(r) for r in t0))
                if not t:
                    continue
                planes = list(hyperplanes(t))
                if 1 not in t:
                    s.push(("drop", t))
                    s.push(("uminfo", t))
                    for blocks in basis_forms(t):
                        s.push(("usub_multi", blocks))
                        s.push(("reflect", t, blocks))
                for (u, _), (v, _) in combinations(planes, 2):
                    s.push(("usub", u, v))
                for w, v in planes:
                    for low, z in hyperplanes(w):
                        s.branch(("anycyc", w, v, low))
                        for shift in (0, z):
                            for tag in ("ucond", "urevcond"):
                                s.push((tag, w, v, low, shift))
    if mode == "inner":
        s.paired_diagram()


SMALL = [()]
for w in SMALL:
    for v in range(1, 8):
        if reduce(v, w) == v and join(w, v) not in SMALL:
            SMALL.append(join(w, v))


def rational_dot(row, index, coordinates):
    """Evaluate a row exactly at the dyadic point returned by the numerical LP."""
    return sum(
        F(value) * F.from_float(float(coordinates[index[key]]))
        for key, value in row.items()
    )


def priced_vertex(a, b, lower=F(0), upper=F(1)):
    """Minimize a convex quadratic on the denominator-1000 grid of this interval."""
    if a <= 0 or not 0 < -b < 2 * a:
        return None
    optimum = lower + (upper - lower) * (-b) / (2 * a)
    grid_point = optimum.limit_denominator(1000)
    return grid_point if lower < grid_point < upper else None


class Solver:
    """Add violated cyclic, mixture and elementary rows, keeping rational row names."""

    def __init__(self, s, c, curve, general=None):
        self.s, self.c, self.curve = s, F(c), curve
        self.gen = self.c + 1 if general is None else F(general)
        self.names = []
        self.rows = []
        self.active = set()
        inv = [
            (n, lin((1, b), (self.gen if n[0] == "general" else self.c, d)))
            for n, b, d in s.invs
        ]
        self.base = s.base + inv
        self.br = s.brs
        self.pairs = {}
        for n, r in inv:
            if n[0] != "mix":
                continue
            f, g = n[1:3]
            if (f, g) in self.pairs:
                continue
            # At a fixed feasible point the slack is a quadratic in p.
            vals = []
            for p in (F(1, 4), F(1, 2), F(3, 4)):
                vals.append(s.m.row(("mix", f, g, str(p)), self.c, curve, self.gen))
            A = lin((8, vals[0]), (-16, vals[1]), (8, vals[2]))
            B = diff(times(2, diff(vals[2], vals[0])), A)
            C = lin((1, vals[1]), (-F(1, 4), A), (-F(1, 2), B))
            self.pairs[f, g] = [A, B, C]
        self.keys = sorted(
            set().union(
                goal,
                xx,
                ss,
                s.m.primary(),
                *(r for n, r in self.base),
                *(r for n, *rs in self.br for r in rs),
                *(r for rs in self.pairs.values() for r in rs),
            )
        )
        self.idx = {a: i for i, a in enumerate(self.keys)}

        def matrix(rows):
            i = []
            j = []
            v = []
            for k, r in enumerate(rows):
                for a, b in r.items():
                    i.append(k)
                    j.append(self.idx[a])
                    v.append(float(b))
            return coo_matrix((v, (i, j)), shape=(len(rows), len(self.keys))).tocsr()

        self.matrix = matrix
        self.E = matrix([r for _, r in self.base])
        self.C = [matrix([r[z] for r in self.br]) for z in range(1, 4)]
        self.Q = [matrix([rs[z] for rs in self.pairs.values()]) for z in range(3)]
        self.pair_list = list(self.pairs)
        self.points = np.array(curve, dtype=float)
        self.h = h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        h.setOptionValue("threads", 1)
        h.setOptionValue("solver", "simplex")
        for k in ("primal", "dual"):
            h.setOptionValue(k + "_feasibility_tolerance", 1e-8)
        m = len(self.keys)
        inf = highspy.kHighsInf
        h.addVars(m, np.full(m, -inf), np.full(m, inf))
        h.changeColCost(self.idx[-1], 1)
        h.setMaximize()
        self.load(self.base)
        initial = sorted(
            set(np.linspace(0, len(curve) - 1, min(5, len(curve))).round().astype(int))
        )
        self.load([self.cyc(i, j) for i in range(len(self.br)) for j in initial])
        self.extra = 0

    def cyc(self, i, j):
        n, b, x, s = self.br[i]
        a, bb = self.curve[j]
        return n + (int(j),), lin((1, b), (a, x), (bb, s))

    def load(self, items):
        batch = []
        for n, r in items:
            if n in self.active:
                continue
            self.active.add(n)
            self.names.append(n)
            self.rows.append((n, r))
            batch.append(r)
        if batch:
            a = self.matrix(batch)
            self.h.addRows(
                len(batch),
                np.zeros(len(batch)),
                np.full(len(batch), highspy.kHighsInf),
                len(a.data),
                a.indptr,
                a.indices,
                a.data,
            )
        return len(batch)

    def clear(self):
        if self.extra:
            self.h.deleteRows(
                self.extra,
                np.arange(len(self.rows), len(self.rows) + self.extra, dtype=np.int32),
            )
            self.extra = 0

    def solve(self, norm, second=None):
        self.clear()
        conditions = (
            [(norm, 1)] if second is None else [(xx, float(norm)), (ss, float(second))]
        )
        loops = 0
        while True:
            loops += 1
            if os.environ.get("R3_TRACE") and (loops <= 2 or loops % 10 == 0):
                print("solve", str(norm)[:30], loops, len(self.rows), flush=True)
            for r, b in conditions:
                self.h.addRow(
                    b,
                    b,
                    len(r),
                    np.array([self.idx[k] for k in r], dtype=np.int32),
                    np.array(list(r.values()), dtype=float),
                )
            self.extra = len(conditions)
            self.h.run()
            if self.h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
                raise RuntimeError(str(self.h.getModelStatus()))
            sol = self.h.getSolution()
            y = np.array(sol.col_value)
            B, X, S = [z @ y for z in self.C]
            slack = (
                B[:, None]
                + X[:, None] * self.points[:, 0]
                + S[:, None] * self.points[:, 1]
            )
            jj = slack.argmin(axis=1)
            items = [
                self.cyc(i, jj[i])
                for i in np.flatnonzero(slack[np.arange(len(jj)), jj] < -1e-7)
            ]
            A, B, C = [z @ y for z in self.Q]
            for i in np.flatnonzero((A > 1e-10) & (B < 0) & (-B < 2 * A)):
                p = -B[i] / (2 * A[i])
                if (A[i] * p + B[i]) * p + C[i] >= -1e-7:
                    continue
                quadratic, linear, _ = self.pairs[self.pair_list[i]]
                rat = priced_vertex(
                    rational_dot(quadratic, self.idx, y),
                    rational_dot(linear, self.idx, y),
                )
                if rat is None:
                    continue
                n = ("mix", *self.pair_list[i], str(rat))
                if n not in self.active:
                    items.append((n, self.s.m.row(n, self.c, self.curve, self.gen)))
            if any(n not in self.active for n, r in items):
                self.clear()
                self.load(items)
                continue
            return self.h.getObjectiveValue(), sol.row_dual[-self.extra :], sol

    def exact(self, norm, tag, target=None):
        *_, sol = self.solve(norm)
        for eps in (1e-8, 1e-10, 1e-12):
            ids = [i for i, w in enumerate(sol.row_dual[: -self.extra]) if w < -eps]
            try:
                bound, dual = recover_dual(self.rows, norm, ids)
                break
            except (ValueError, AssertionError):
                continue
        else:
            raise ValueError(f"Cannot reconstruct {tag}")
        return dict(
            id=tag,
            mode=self.s.mode,
            bound=str(bound),
            target=target,
            weights=[(n, str(w)) for n, w in dual],
        )


class StaticSolver(old.Program):
    """Solve all licensed source rows together after stripping unused coordinates."""

    def __init__(self, s, c, curve, general=None):
        os.environ["R2_PEEL"] = "1"
        super().__init__(s, c, curve, general)
        self.names = [n for n, _ in self.rows]
        self.br = s.brs
        self.gen = self.general


def frontier(args):
    O, I = [old.Search.empty(mode) for mode in ("outer", "inner")]
    for s in (O, I):
        grow(s, s.mode, args.size)
        print(s.mode, len(s.base), len(s.invs), len(s.brs), flush=True)
    data = json.loads(Path(args.seed).read_text())
    c = F(data["c"])
    curve = [tuple(map(F, p)) for p in data["curve"]]
    grid = lambda z: F(ceil((z + args.slack) * 10**6), 10**6)
    for it in range(args.steps):
        o = Solver(O, c, curve)
        i = Solver(I, c, curve)
        if args.extract:
            out = dict(
                c=str(c),
                curve=data["curve"],
                identities=[o.exact(O.m.primary(), "outer")],
            )
            assert F(out["identities"][0]["bound"]) < c
            for j, (a, b) in enumerate(curve):
                e = i.exact(lin((a, xx), (b, ss)), "branch" + str(j), j)
                print(j, float(F(e["bound"])), flush=True)
                assert F(e["bound"]) < 1
                out["identities"].append(e)
            Path(args.output).write_text(json.dumps(out, separators=(",", ":")))
            return
        cc = o.solve(O.m.primary())[0]
        dirs = np.unique(
            np.r_[
                np.linspace(0.025, 0.975, args.points),
                1 - 1 / np.geomspace(40, 2e5, 25),
                np.geomspace(0.0001, 0.02, 6),
            ]
        )
        pairs = []
        for t in dirs:
            _, (a, b), _ = i.solve(t, 1 - t)
            if a > 0 and b > 0 and b < 550:
                pairs.append((grid(a), grid(b)))
        curve = old.hull(pairs)
        c = grid(cc)
        print(
            it,
            "upper",
            float(c),
            "curve",
            len(curve),
            "tail",
            tuple(map(float, curve[0])),
            "middle",
            [
                (round(float(a), 3), round(float(b), 3))
                for a, b in curve
                if 3.8 < a < 4.2
            ],
            flush=True,
        )
        Path(args.output).write_text(
            json.dumps(dict(c=str(c), curve=[[str(a), str(b)] for a, b in curve]))
        )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--size", type=int, default=32)
    ap.add_argument("--steps", type=int, default=35)
    ap.add_argument("--points", type=int, default=55)
    ap.add_argument("--slack", type=float, default=0.00015)
    ap.add_argument("--seed", default="r2_weights.json")
    ap.add_argument("--output", default="r3_candidate.json")
    ap.add_argument("--extract", action="store_true")
    frontier(ap.parse_args())
