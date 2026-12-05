"""Rebuild the retained R5 relaxation from cover formulas. Optional numerical basis discovery uses --solve."""

from fractions import Fraction as Q
from math import gcd, lcm
from r4_certificates import ROWS as PREVIOUS
from r5_certificates import ROWS, RAY


if not __debug__:
    raise RuntimeError("Run without -O so formula reconstruction is checked")


class Form(dict):
    """Linear form with rational coefficients, including negative coefficients."""

    def __add__(self, other):
        if other == 0:
            return self
        return Form(
            {k: self.get(k, 0) + other.get(k, 0) for k in self.keys() | other.keys()}
        )

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1) * other

    def __rmul__(self, factor):
        return Form({k: factor * v for k, v in self.items()})

    def __truediv__(self, d):
        return Q(1, d) * self

    def __neg__(self):
        return (-1) * self


def var(k):
    return Form({k: 1})


def primitive(row):
    den = lcm(*(Q(v).denominator for v in row.values()))
    v = {k: int(den * a) for k, a in row.items() if a}
    d = gcd(*v.values())
    return {k: a // d for k, a in v.items()}


def rebuild():
    proposed = {k: Form(v) for k, v in PREVIOUS.items() if k in ROWS}
    for p, prefix in [("B", "o"), ("C", "a")]:

        def v(k):
            return var(p + k)

        n, t, N, M, a, F, z, o, L, P = map(
            var, ["n", "t", "N", "M", "a", "F", "z", "o", "L", prefix]
        )
        m, b, c, d, f, r, rho, V, u, h0, h1, h2 = map(
            v, "m b c d f r rho v u h0 h1 h2".split()
        )
        X, A, T, J, Z, unc, rt, rall, xr, xs, xd, good, low, e = map(
            v, "X A T J Z unc rt rall xr xs xd jgood jlow missing".split()
        )
        ix, ia, it, ij, iu = map(v, "ix ia it ij iunc".split())
        hj = v("hj")
        hs = sum(v("h" + k) for k in "xatj")
        h = h0 + rho
        pr = c - r - V
        B0 = (
            (
                3 * M / 2 + 2 * o + 3 * L / 2
                if p == "B"
                else 3 * N / 2 + 2 * a - F / 2 + z / 2
            )
            + (b - c)
            + b / 2
            + rho / 4
            + u / 8
        )
        D0 = 3 * (P + m) - 2 * c + r + V
        E0 = 3 * (P + m) - b

        def add(key, form):
            proposed[p + "." + key] = form

        def cover(key, price):
            add(key, t - price)

        def residual(key, price):
            cover(
                key + ("lift" if p == "C" else ""),
                E0 + price + (-F + 5 * (n - a - m) if p == "C" else Form()),
            )

        for k in "xat":
            add("help" + k, v("j" + k) - v("h" + k))
            B = Q(1, 4 if k == "x" else 8)
            for i in [1, 2, 4]:
                add(
                    "save" + k + str(i),
                    B * (v(k.upper()) - v("j" + k))
                    + B
                    * Q(1, 4**i)
                    * ((1 + Q(3 * i, 4)) * v("j" + k) - Q(3, 4) * v("h" + k))
                    - v("s" + k),
                )
        add("repT", rt - 2 * (rho - r + u))
        add("allrepT", rall - 2 * (rho - r + h0 - V))
        add("subT", rall - T)
        add("unc", unc + Z - A)
        add("richsplit", J - good - low)
        add("xsplit", X - xr - xs - xd)
        add("allabsent", e + hs - pr)
        leg = B0 - J - A / 2 - unc / 2 + Z / 8
        cover("legstrong", leg)
        cover("legstrongrepeat0", leg - (rho - r) / 4)
        cover("cleanRichrepeat", D0 - Q(11, 16) * good + (c - rho - V - e - hs - u) / 2)
        add("inner.classes", c - d - ix - ia - it - ij)
        q = Q(1, 3)
        residual(
            "inner.q1/3",
            3 * c
            - 2 * d
            + 4 * q * d
            - q * ix
            - (1 - q) * h
            - q * ia
            + (q - q * q) * iu
            - q * (2 - q) * it,
        )
        residual("inner.cleanleg", 3 * c - 2 * d - h - 2 * ij - ia / 2 - 3 * iu / 2)
        q = Q(7, 12)
        hi = q * (2 - q)
        residual(
            "innerbias7/12",
            3 * c
            - 2 * d
            + 2 * (q + hi) * d
            - 2 * (hi - q) * f
            - hi * ix
            - (1 - hi) * h
            - q * q * ia
            - hi * hi * it,
        )
        residual("tail3a", 2 * c + 3 * d - 2 * f + h2 - h1)
        residual("tail3b", 2 * c + 2 * d + 3 * f - h2)
        saving = X / 2 + xd / 4 + A / 4 + low / 4 + T / 2
        price = D0 + 2 * pr + (pr - e - hs) / 4 - saving
        cover("pagesxrich", price)
        cover("pagespatchrich", price + c - r - d - xs / 2)
        cover(
            "hybridN", D0 + 2 * pr + (rho - r + h0 - V) / 2 - saving - Z / 4 + rall / 4
        )
        cover(
            "freepreferredY", D0 + (rho - r + u) + 2 * (c - r - d) - xr - xs + v("jx")
        )

        def cohort(key, q, bias, allreps, split):
            mlo = min(q, 1 - bias)
            double = mlo * (2 - mlo)
            full = q * (2 - q)
            xsave = q * xs + bias * xr + double * xd if split else q * X
            lmax = max(q, bias, double) if split else q
            allowed = (
                D0
                + 4 * q * (pr if allreps else c - r)
                + (1 - q) * (rho - r + (h0 - V if allreps else u))
                - xsave
                - q * A
                + (q - mlo * mlo) * unc
                - full * T
                + (full - q) * (rall if allreps else rt)
                - mlo * mlo * low
                + mlo * mlo * (1 - q) * hj
            )
            if allreps:
                allowed += q * V / 2
            for k, lv in [("x", lmax), ("a", q), ("t", full)]:
                allowed += lv * ((1 - q) ** 2 * v("j" + k) + q * (1 - q) * v("h" + k))
            cover(key, allowed)

        cohort("helpconv(1/2,1,1)", Q(1, 2), Q(1, 2), True, False)
        cohort("preferred(1/6,5/6,N,1,1)", Q(1, 6), Q(5, 6), False, True)
        cohort("preferred(1/12,1/2,N,1,1)", Q(1, 12), Q(1, 2), False, True)
        cohort("preferred(5/12,7/12,N,1,1)allreps", Q(5, 12), Q(7, 12), True, True)
        for name, i, both, af, tf, refine in [
            ("expanded(2,Y,Y,Y)", 2, True, "union", "union", False),
            ("adapt2exactt", 2, False, "j", "exact", False),
            ("both1exactt", 1, True, "j", "exact", False),
            ("expanded(3,N,N,N)exactt", 3, False, "j", "exact", False),
            ("both2repeat0exactt", 2, True, "j", "exact", True),
        ]:

            def cost(k, rule):
                return {
                    "j": v("j" + k) / 2,
                    "union": 3 * v("h" + k) / 8,
                    "exact": v(k.upper()) / 2 - 4 * v("s" + k),
                }[rule]

            slope = Q(i + 3, 2 ** (i + 3))
            intercept = 1 - (1 + Q(i, 4)) * Q(1, 2**i) - i * slope
            groups = 2 * (pr - v("jx") - v("ja") - v("jt"))
            price = (
                B0 - v("sx") - T / 2 + cost("t", tf) + slope * T + intercept * groups
            )
            if both:
                price += (
                    -(A - Z) / 8 - Z / 2 + cost("a", af) + slope * Z + 2 * intercept * e
                )
            else:
                price -= v("sa")
            if refine:
                price -= (rho - r) / 4
            cover(name, price)
    out = {}
    for name in ROWS:
        f = proposed[name]
        assert all(a >= 0 for k, a in f.items() if k not in RAY), (
            name,
            "unsafe projection",
        )
        row = primitive({k: a for k, a in f.items() if k in RAY})
        assert row == ROWS[name], (name, row, ROWS[name])
        out[name] = row
    return out


if __name__ == "__main__":
    import sys

    rows = rebuild()
    print("Independently rebuilt", len(rows), "integer rows")
    if "--solve" in sys.argv:
        from scipy.optimize import linprog

        cols = list(RAY)
        opt = linprog(
            [-int(k == "t") for k in cols],
            A_ub=[[r.get(k, 0) for k in cols] for r in rows.values()],
            b_ub=[0] * len(rows),
            bounds=[(1, 1) if k == "n" else (0, None) for k in cols],
        )
        assert opt.success
        print("Numerical discovery only", -opt.fun)
