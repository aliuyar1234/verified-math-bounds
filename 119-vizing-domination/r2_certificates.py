"""Rational outer LPs for the universal counting inequalities. HiGHS proposes multipliers."""

from fractions import Fraction as F
from functools import cached_property
from itertools import product
import argparse
import numpy as np
from scipy.sparse import coo_matrix

ZERO, ONE = F(0), F(1)


def Q(a):
    return a if isinstance(a, F) else F(a)


class Expr:
    def __init__(self, m, v, lo, hi):
        self.m, self.v, self.lo, self.hi = m, v, lo, hi

    def cast(self, a):
        return a if isinstance(a, Expr) else Expr(self.m, {-1: Q(a)}, Q(a), Q(a))

    def __add__(self, a):
        a = self.cast(a)
        co = self.v.copy()
        for i, k in a.v.items():
            co[i] = co.get(i, 0) + k
        return Expr(
            self.m, {i: k for i, k in co.items() if k}, self.lo + a.lo, self.hi + a.hi
        )

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, a):
        return self + (-self.cast(a))

    def __rsub__(self, a):
        return self.cast(a) + (-self)

    def __truediv__(self, a):
        return self * (1 / Q(a))

    def __mul__(self, a):
        if isinstance(a, Expr):
            if a.lo == a.hi:
                return self * a.lo
            if self.lo == self.hi:
                return a * self.lo
            return self.m.times(self, a)
        a = Q(a)
        pair = (self.lo * a, self.hi * a)
        return Expr(
            self.m, {i: k * a for i, k in self.v.items() if k * a}, min(pair), max(pair)
        )

    __rmul__ = __mul__


class EmptyBox(Exception):
    pass


class LP:
    def __init__(self, refined=None):
        self.bounds = []
        self.names = []
        self.rows = []
        self.memo = {}
        self.factors = {}
        self.refined = refined or {}

    def var(self, name, lo, hi):
        lo, hi = Q(lo), Q(hi)
        if (
            name != "product"
            and (key := (name, self.names.count(name))) in self.refined
        ):
            left, right = self.refined[key]
            lo = max(lo, left)
            hi = min(hi, right)
        if lo > hi:
            raise EmptyBox(name, lo, hi)
        i = len(self.bounds)
        self.bounds.append((lo, hi))
        self.names.append(name)
        return Expr(self, {i: ONE}, lo, hi)

    def ge(self, l, r=0):
        self.rows.append((l - r).v)

    def equal(self, l, r):
        self.ge(l, r)
        self.ge(r, l)

    def times(self, a, b):
        key = tuple(sorted((tuple(sorted(a.v.items())), tuple(sorted(b.v.items())))))
        if key in self.memo:
            return self.memo[key]
        vals = [x * y for x, y in product([a.lo, a.hi], [b.lo, b.hi])]
        v = self.var("product", min(vals), max(vals))
        self.memo[key] = v
        self.factors[next(iter(v.v))] = (a.v, b.v)
        for x, y in [(a.lo, b.lo), (a.hi, b.hi)]:
            self.ge(v, x * b + y * a - x * y)
        for x, y in [(a.hi, b.lo), (a.lo, b.hi)]:
            self.ge(x * b + y * a - x * y, v)
        if (
            len(a.v) != 1
            or len(b.v) != 1
            or -1 in a.v
            or -1 in b.v
            or list(a.v.values()) != [1]
            or list(b.v.values()) != [1]
        ):
            expanded = a.cast(0)
            for i, ai in a.v.items():
                for j, bj in b.v.items():
                    if i < 0 and j < 0:
                        term = a.cast(1)
                    elif i < 0 or j < 0:
                        h = max(i, j)
                        term = Expr(self, {h: ONE}, *self.bounds[h])
                    else:
                        term = self.times(
                            Expr(self, {i: ONE}, *self.bounds[i]),
                            Expr(self, {j: ONE}, *self.bounds[j]),
                        )
                    expanded += ai * bj * term
            self.equal(v, expanded)
        return v

    @cached_property
    def matrix(self):
        ii = []
        jj = []
        vv = []
        rhs = []
        for n, d in enumerate(self.rows):
            rhs.append(float(d.get(-1, 0)))
            for i, c in d.items():
                if i >= 0:
                    ii.append(n)
                    jj.append(i)
                    vv.append(-float(c))
        return coo_matrix(
            (vv, (ii, jj)), shape=(len(rhs), len(self.bounds))
        ).tocsr(), np.array(rhs)

    @cached_property
    def elastic_solver(self):
        import highspy
        from scipy.sparse import hstack

        M, b = self.matrix
        M = hstack((M, -np.ones((len(b), 1))), format="csr")
        n = len(self.bounds)
        solver = highspy.Highs()
        solver.silent()
        solver.setOptionValue("solver", "simplex")
        solver.setOptionValue("threads", 1)
        solver.addVars(
            n + 1,
            np.array([float(l) for l, h in self.bounds] + [0]),
            np.array([float(h) for l, h in self.bounds] + [highspy.kHighsInf]),
        )
        solver.changeColCost(n, 10.0)
        solver.addRows(
            len(b),
            np.full(len(b), -highspy.kHighsInf),
            b,
            M.nnz,
            M.indptr,
            M.indices,
            M.data,
        )
        return solver

    def bound(self, index=0, sign=1):
        # The elastic LP supplies a dual proposal even when the counting LP is infeasible.
        import highspy

        solver = self.elastic_solver
        solver.changeColCost(index, float(sign))
        solver.run()
        assert solver.getModelStatus() == highspy.HighsModelStatus.kOptimal
        multipliers = solver.getSolution().row_dual
        solver.changeColCost(index, 0.0)
        # Any nonnegative multiples of rows are valid on the original feasible region.
        # Round each multiplier independently. The signed residual is bounded exactly over the variable box.
        grad = {index: F(sign)}
        const = ZERO
        for lam, row in zip(multipliers, self.rows):
            if lam >= -1e-10:
                continue
            v = F(float(-lam)).limit_denominator(10**8)
            if not v:
                continue
            for i, c0 in row.items():
                grad[i] = grad.get(i, 0) - v * c0
        const = grad.pop(-1, 0)
        val = const + sum(
            c * (self.bounds[i][0] if c >= 0 else self.bounds[i][1])
            for i, c in grad.items()
        )
        return val


def moment_cap(K, threshold, y):
    a = max(ZERO, threshold)
    c = K + 2
    b = K - 2
    if not y or b * a >= c * y:
        return c * a
    return max(c * a, (c * y + b * a) ** 2 / (4 * b * y) - 2 * y)


def make(box, T, refined=None, floor_t=F(2, 3)):
    xl, xh, yl, yh = box
    m = LP(refined)
    var = m.var
    ge = m.ge
    eq = m.equal
    t = var("t", floor_t, T)
    e = 3 * t - 2
    x = var("x", xl, xh)
    y = var("y", yl, yh)
    ge(y, x)
    xy = x * y

    def side(x, y):
        cap = max(ZERO, 3 * T - 2 + x.hi - y.lo)
        zh = min(y.hi, cap / (2 - x.hi))
        z = var("z", 0, zh)

        # Keep the named quantities bounded to their actual physical ranges, including when a box is infeasible.
        def v(key, hi=1, lo=0):
            return var(key, lo, max(Q(lo), Q(hi)))

        A, B, C, E = [v(j, cap) for j in ("A", "B", "C", "E")]
        O = v("O", cap / 2)
        dup = v("dup", cap / 2)
        ge(A, dup)
        ge(B, dup)
        ge(E, 2 * O)
        f = v("f", min(ONE, 1 - y.lo + zh), 1 - y.hi)
        eq(f, 1 - y + z)
        eq(A + B + C + E + (2 - x) * z, e + x - y)
        a = v("a", min(T, y.hi * (1 - x.lo) + cap))
        b = v("b", min(T, xy.hi + 2 * cap))
        w = v("w", T - y.lo)
        eq(a, y - xy + B - A)
        eq(b, xy + 2 * A - B)
        eq(w, t - y - A)
        h = v("savings", cap)
        ge(E, 2 * O + h)
        loss = v("loss", F(7, 3) * cap)
        ge(F(7, 3) * h, loss)
        S = v(
            "S",
            min(T, T - y.lo * (1 - x.hi) + cap),
            max(ZERO, F(2, 3) - y.hi * (1 - x.lo) - F(7, 3) * cap),
        )
        eq(S, t - a - C - loss)
        D = v("defect", cap)
        eq(D, C + O + dup)
        L = v("L", (1 + y.hi + zh) / 2, (1 + y.lo) / 2)
        eq(L, (1 + y + z) / 2)
        boost = v("boost", y.hi)
        ge(y, boost)
        phi_hi = min(
            T,
            (2 * T + cap) / (3 - 3 * y.hi),
            (2 * T + (a.hi + cap) / 2) / (3 - 2 * y.hi - zh),
        )
        phi = v("phi", phi_hi, max(x.lo / 2, S.lo / (2 * f.hi)))
        ge(2 * phi, x)
        ge(t, phi)
        ge(2 * f * phi, S)
        P = v("P", T)
        Pw = v("Pw", w.hi)
        Pb = v("Pb", b.hi)
        Pa = v("Pa", a.hi)
        eq(P, Pw + Pb + Pa)
        ge(f * w, Pw)
        ge(f * b, Pb)
        ge(f * a, Pa)
        ge(y * S + f * dup, Pa + Pb)
        ge((1 + z) * b + f * dup + y * O, 2 * Pb)
        ge(f * S + f * (C + O), 2 * Pw + Pb)
        ge((1 + z) * S + Pa + f * D, 2 * P)
        Y = v("Y", x.hi * f.hi)
        ge(f * x, Y)
        ge(Y, f * x - (E - 2 * O - h))
        JY = v("JY", T)
        ge(JY, (2 - y + boost) * Y - f * (e + y))
        ge(L * Y + f * D / 2, JY)
        # Isolated-column exchange. I is incidence size. F0 is the lost size and B also pays for bad witnesses.
        F0 = v("F0", min(cap, xy.hi))
        I = v("I", xy.hi)
        eq(I, xy - F0)
        ge(B, F0 + dup)
        J = v("J", xy.hi + cap)
        ge(J, (2 - y + boost) * I - y * (e + y))
        ge(z * t + L * (C + B - F0 - dup) + y * (dup + O) / 2, J)
        ge(z * t + L * (C + 2 * A) + y * (dup + O) / 2, J)
        return locals()

    a = side(x, y)
    b = side(y, x)
    PP = var("PP", 0, xy.hi)
    ge(xy, PP)
    for q, r in [(a, b), (b, a)]:
        X, Y, Z, L, D = q["x"], q["y"], q["z"], q["L"], q["D"]
        phi = q["phi"]
        S = q["S"]
        f = q["f"]
        C = q["C"]
        O = q["O"]
        P = q["P"]
        Pw = q["Pw"]
        Pb = q["Pb"]
        ge(r["boost"], (2 - Y + q["boost"]) * X - (e + Y))
        ge(r["a"], (2 - Y + q["boost"]) * X - (e + Y))
        cp = var("CP", 0, C.hi)
        ge(C, cp)
        ge((1 + Z) * X + PP + cp + q["dup"] + O, 2 * r["a"])
        ge(
            Z * t
            + L * (C - cp + q["B"] - q["F0"] - q["dup"] + xy - PP)
            + Y * (q["dup"] + O + cp) / 2,
            q["J"],
        )
        ge(
            Z * t
            + L * (C - cp + q["B"] - q["F0"] - q["dup"])
            + (1 + Z) * (xy - PP)
            + Y * (q["dup"] + O),
            q["J"],
        )
        zc = var("ZC", 0, C.hi)
        for n in range(17):
            v = F(n, 16)
            ge(zc, 2 * v * (cp - xy + PP - q["dup"] - O) - v * v * X)
        # alpha = a-weighted row mass. It includes the opposite packing-center rows.
        alpha = var("alpha", 0, q["a"].hi * (1 + Y.hi + Z.hi) / 2 + q["D"].hi / 2)
        ge(alpha, Y * r["a"] - L * (xy - PP) - Y * D / 2)
        mu = var("mu", 0, T)
        ge(L * phi + D / 4, mu)
        ge((1 + Z) * phi + (q["a"] + D) / 2, 2 * mu)
        # Local domination bounds gamma(S) <= |S|/K + c phi + rho/2.
        for K, ck in [
            (F(2), F(0)),
            (F(7, 2), F(3, 7)),
            (F(4), F(15, 28)),
            (F(5), F(103, 140)),
        ]:
            coeff = K * (1 - Y / 2 - ck * r["phi"])
            coeffW = K * (f - Y / 2 - ck * r["phi"])
            ge(t + (K - 1) * mu, coeff * phi)
            ge(
                q["w"]
                + (K - 1) * f * phi / 2
                + (K + 1) * q["b"] / 4
                + (K - 1) * (C + O) / 4,
                coeffW * phi,
            )
            base = K * (1 - ck * q["phi"] - X / 2)
            ge(K * q["a"] + q["b"], base * Y)
            ge(K * (q["w"] - O) + t - q["a"] - C, base * f)
            ge(
                2 * f * t + (K - 3) * P + 2 * (1 + Z) * (q["b"] + O) + 2 * f * C,
                coeff * S,
            )
            ge(
                2 * f * (q["w"] + q["b"] + O) + (K - 3) * Pw + (K - 2) * Pb - 2 * zc,
                coeffW * S,
            )
            ge(Y * t - alpha + (K - 1) * q["J"], coeff * q["I"])
            if K > 2:
                threshold = f - Y / 2 - (K * ck / (K - 2)) * r["phi"]
                lo, hi = threshold.lo, threshold.hi
                vl, vh = moment_cap(K, lo, Y.hi), moment_cap(K, hi, Y.hi)
                envelope = (
                    vl + (threshold - lo) * ((vh - vl) / (hi - lo))
                    if hi > lo
                    else threshold.cast(vl)
                )
                ge(
                    2 * f * (q["w"] + O)
                    + (K - 3) * Pw
                    + envelope * q["b"]
                    + 2 * Y * (q["loss"] + C)
                    + K * f * q["dup"]
                    - 2 * zc,
                    coeffW * S,
                )
                # p <= n/l. The positive part gained by choosing between the two row bounds
                # pays for a b-token's excess above the threshold, up to block repetitions.
                if threshold.lo >= Y.hi:
                    ge(
                        2 * f * (q["w"] + q["b"] + O)
                        + (K - 3) * Pw
                        + (K - 2) * (threshold * q["b"] + f * q["dup"])
                        - 2 * zc,
                        coeffW * S,
                    )
                else:
                    ceiling = max(Y.hi, threshold.hi)
                    ge(
                        2 * f * (q["w"] + q["b"] + O)
                        + (K - 3) * Pw
                        + (K - 2) * (ceiling * q["b"] + f * q["dup"])
                        - 2 * zc,
                        coeffW * S,
                    )
    # Optimize the packing itself, balancing score 2|Q| against its central token mass.
    alts = []
    for q, r in [(a, b), (b, a)]:
        X, Y, psi = q["x"], q["y"], r["phi"]
        H = F(2)
        V = lambda name, lo, hi: var("alt_" + name, lo, max(lo, hi))
        p = V("r", max(ZERO, Y.lo - q["a"].hi / H), Y.hi)
        ge(Y, p)
        alpha = V("a", 0, q["a"].hi)
        penalty = alpha + H * (Y - p)
        ge(q["a"], penalty)
        ge(r["J"] + H * r["F0"], X * penalty)
        ge(r["JY"] + H * (r["f"] * Y - r["Y"]), r["f"] * penalty)
        cap = max(ZERO, 3 * T - 2 + X.hi - p.lo)
        z = V("z", 0, min(p.hi, cap / (2 - X.hi)))
        f = V("f", 1 - p.hi, min(ONE, 1 - p.lo + z.hi))
        eq(f, 1 - p + z)
        A, B, C, E = [V(j, 0, cap) for j in ("A", "B", "C", "E")]
        O = V("O", 0, cap / 2)
        du = V("dup", 0, cap / 2)
        eq(A + B + C + E + (2 - X) * z, e + X - p)
        ge(A, du)
        ge(B, du)
        ge(E, 2 * O)
        eq(alpha, p * (1 - X) + B - A)
        b0 = V("b", 0, min(T, p.hi * X.hi + 2 * cap))
        eq(b0, p * X + 2 * A - B)
        w = V("w", 0, T - p.lo)
        eq(w, t - p - A)
        loss = V("loss", 0, F(7, 3) * cap)
        ge(F(7, 3) * (E - 2 * O), loss)
        S = V("S", 0, T)
        eq(S, t - alpha - C - loss)
        pw = V("Pw", 0, T)
        pb = V("Pb", 0, b0.hi)
        ge(f * w, pw)
        ge(f * b0, pb)
        ge((1 + z) * b0 + f * du + p * O, 2 * pb)
        ge(f * S + f * (C + O), 2 * pw + pb)
        ge(2 * f * q["phi"], S)
        pp = V("PP", 0, min(X.hi * p.hi, alpha.hi))
        ge(X * p, pp)
        ge(alpha, pp)
        cp = V("CP", 0, cap)
        ge(C, cp)
        ge((1 + z) * X + pp + cp + du + O, 2 * r["a"])
        for K, ck in [
            (F(2), F(0)),
            (F(7, 2), F(3, 7)),
            (F(4), F(15, 28)),
            (F(5), F(103, 140)),
        ]:
            target = K * (f - Y / 2 - ck * psi) * S
            ge(2 * f * (w + b0 + O) + (K - 3) * pw + (K - 2) * pb, target)
            if K > 2:
                h0 = f - Y / 2 - K * ck * psi / (K - 2)
                lo, hi = h0.lo, h0.hi
                vl, vh = moment_cap(K, lo, p.hi), moment_cap(K, hi, p.hi)
                env = (
                    vl + (h0 - lo) * ((vh - vl) / (hi - lo)) if hi > lo else h0.cast(vl)
                )
                ge(
                    2 * f * (w + O)
                    + (K - 3) * pw
                    + env * b0
                    + 2 * p * (loss + C)
                    + K * f * du,
                    target,
                )
        alts.append(
            dict(
                p=p,
                alpha=alpha,
                score=penalty,
                z=z,
                f=f,
                A=A,
                B=B,
                C=C,
                E=E,
                O=O,
                du=du,
                cp=cp,
                pp=pp,
                X=X,
                loss=loss,
            )
        )
    for q, r in [(alts[0], alts[1]), (alts[1], alts[0])]:
        p, z, f, C, B, E, O, du, cp, pp, X, loss = [
            q[k]
            for k in ("p", "z", "f", "C", "B", "E", "O", "du", "cp", "pp", "X", "loss")
        ]
        score = r["score"]
        L = (1 + p + z) / 2
        right = z * t + 2 * (B - du) + p * (du + O) / 2
        ge(right + L * C, p * score)
        ge(right + L * (C - cp + X * p - pp) + p * cp / 2, p * score)
        ge(right + L * (C - cp) + (1 + z) * (X * p - pp) + p * (du + O) / 2, p * score)
        ge(
            L * f * X + f * (C + O + du) / 2 + 2 * (E - 2 * O - F(3, 7) * loss),
            f * score,
        )
    ge(2 * (b["f"] * a["P"] + a["f"] * b["P"]), a["S"] * b["S"])
    return m


def tighten(box, U, lp, rounds=1, floor_t=F(2, 3)):
    refined = {}
    for _ in range(rounds):
        seen = {}
        for i, name in enumerate(lp.names):
            if name not in {
                "t",
                "x",
                "y",
                "z",
                "phi",
                "S",
                "boost",
                "A",
                "B",
                "C",
                "loss",
                "Pw",
                "Pb",
            }:
                continue
            j = seen.get(name, 0)
            seen[name] = j + 1

            def floor(q):
                return (q * 10**7).__floor__() * F(1, 10**7)

            lo, hi = lp.bounds[i]
            l = max(lo, floor(lp.bound(i, 1)))
            h = min(hi, -floor(lp.bound(i, -1)))
            if l > h:
                raise EmptyBox(name, l, h)
            refined[(name, j)] = l, h
        lp = make(box, U, refined, floor_t)
    return lp


def certify(T, show=False, floor_t=F(2, 3), subbox=None):
    # Cover the full ordered triangle. Geometrically redundant boxes are trimmed exactly.
    todo = [subbox or (ZERO, T, ZERO, T)]
    hist = {}
    while todo:
        xl, xh, yl, yh = todo.pop()
        eps = 3 * T - 2
        xl = max(xl, yl - eps)
        xh = min(xh, yh)
        yl = max(yl, xl)
        yh = min(yh, xh + eps)
        if xl > xh or yl > yh:
            continue
        box = (xl, xh, yl, yh)
        m = make(box, T, floor_t=floor_t)
        val = m.bound()
        if val < T and max(xh - xl, yh - yl) < F(1, 30):
            try:
                m = tighten(box, T, m, floor_t=floor_t)
                val = m.bound()
            except EmptyBox:
                val = T
        if val >= T:
            level = round(float(max(xh - xl, yh - yl)), 3)
            hist[level] = hist.get(level, 0) + 1
            continue
        if max(xh - xl, yh - yl) < F(1, 3000):
            return False, box, float(val), hist
        if xh - xl >= yh - yl:
            mid = (xl + xh) / 2
            todo.extend([(xl, mid, yl, yh), (mid, xh, yl, yh)])
        else:
            mid = (yl + yh) / 2
            todo.extend([(xl, xh, yl, mid), (xl, xh, mid, yh)])
    return True, sum(hist.values()), hist


def _slice(task):
    threshold, lower, j, n = task
    box = (threshold * j / n, threshold * (j + 1) / n, 0, threshold)
    return certify(threshold, floor_t=lower, subbox=box)


def certify_slices(lower, threshold):
    from concurrent.futures import ProcessPoolExecutor

    with ProcessPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(_slice, [(threshold, lower, j, 16) for j in range(16)]))
    if not all(result[0] for result in results):
        return next(r for r in results if not r[0])
    return True, sum(r[1] for r in results)


def hard_examples():
    from math import comb

    lines = [frozenset((i, (i + 1) % 7, (i + 3) % 7)) for i in range(7)]
    assert all(len(a & b) == 1 for j, a in enumerate(lines) for b in lines[j + 1 :])
    assert all(sum(i in a for a in lines) == 3 for i in range(7))
    subsets = [
        (
            i.bit_count(),
            sum(
                (i & sum(1 << j for j in line)) == sum(1 << j for j in line)
                for line in lines
            ),
        )
        for i in range(128)
    ]
    assert max(n for n, full in subsets if full == 0) == 4
    print("Fano fractional/integral loss per block:", F(7, 3), 3)
    for arity, ms in [(2, [8, 32, 101, 1001]), (3, [9, 30, 99, 999])]:
        for m in ms:
            k = m - arity + 1
            ne = comb(m, arity)
            n = ne + m + ne * comb(m - arity, arity) // 2
            assert min(m - j + (comb(j, arity) + 1) // 2 for j in range(m + 1)) == k
            weights = F(1, comb(m - 1, arity - 1))
            assert weights <= F(1, 2) and ne * weights == F(m, arity)
            print("split a,m,n,gamma,rho,psi:", arity, m, n, k, 1, F(m, arity * k))


def verify_barrier():
    from r2_witness import values

    x = F(".0307083908")
    coords = list(
        map(
            F,
            [
                ".68893494",
                x,
                ".0139698330",
                ".0000417445",
                0,
                ".0520146190",
                0,
                ".1213674443",
                ".4680076452",
                ".2537091076",
                ".0140146888",
                ".0022954265",
                ".0009012609",
                0,
                ".00040126416",
                ".0157169688",
                ".0001875849",
                0,
                x,
                ".0139797038",
                0,
                0,
                0,
                ".1210096815",
                ".0518612921",
                ".2533815010",
                ".0144512063",
            ],
        )
    )
    constraints, q = values(coords)
    assert min(coords) >= 0 and min(constraints) >= 0
    orig = {
        "t": "t",
        "x": "x",
        "y": "x",
        "z": "z",
        "A": "A",
        "B": "B",
        "C": "C",
        "E": "E",
        "O": "O",
        "dup": "du",
        "f": "f",
        "a": "a",
        "b": "b",
        "w": "w",
        "savings": "h",
        "loss": "loss",
        "S": "S",
        "defect": "D",
        "L": "L",
        "boost": "boost",
        "phi": "phi",
        "P": "P",
        "Pw": "Pw",
        "Pb": "Pb",
        "Pa": "Pa",
        "Y": "Y",
        "JY": "Jy",
        "F0": "F0",
        "I": "I",
        "J": "J",
        "PP": "PP",
        "CP": "cp",
        "ZC": "zc",
        "alpha": "alpha",
        "mu": "mu",
    }
    alt = {
        "r": "p",
        "a": "al",
        "z": "z2",
        "f": "f2",
        "A": "A2",
        "B": "B2",
        "C": "C2",
        "E": "E2",
        "O": "O2",
        "dup": "du2",
        "b": "b2",
        "w": "w2",
        "loss": "los2",
        "S": "S2",
        "Pw": "pw2",
        "Pb": "pb2",
        "PP": "ppc",
        "CP": "cp2",
    }
    lp = make((x, x, x, x), coords[0])
    v = []

    def val(row):
        return sum(c * (1 if i < 0 else v[i]) for i, c in row.items())

    for i, name in enumerate(lp.names):
        if name == "product":
            a, b = lp.factors[i]
            result = val(a) * val(b)
        elif name.startswith("alt_"):
            result = q[alt[name[4:]]]
        else:
            result = q[orig[name]]
        v.append(result)
        lo, hi = lp.bounds[i]
        assert lo <= result <= hi, (name, result, lo, hi)
    assert all(val(row) >= 0 for row in lp.rows)
    print("unlinearized rational witness t,x,y:", coords[0], x, x)
    print(
        "witness checks: all scalar inequalities and all lifted rows with exact products passed"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("threshold", nargs="?")
    parser.add_argument(
        "--lower",
        default="2/3",
        help="Previously proved lower endpoint of the interval",
    )
    parser.add_argument(
        "--slices",
        action="store_true",
        help="Cover the ordered domain in 16 parallel strips",
    )
    a = parser.parse_args()
    if a.threshold:
        lower, upper = F(a.lower), F(a.threshold)
        assert F(2, 3) <= lower < upper <= F(7, 10)
        result = (
            certify_slices(lower, upper) if a.slices else certify(upper, floor_t=lower)
        )
        print(lower, upper, result, flush=True)
    else:
        hard_examples()
        verify_barrier()
        for low, high in [(F(2, 3), F(".688")), (F(".688"), F(".68875"))]:
            result = certify(high, floor_t=low)
            assert result[0], result
            print("exact box certificate:", low, high, "leaves", result[1], flush=True)
