"""Outward rational interval consequences of the packing partition equalities."""

from fractions import Fraction as F
from r2_certificates import EmptyBox


def close(box, t, ref):
    out = dict(ref)
    a, b, c, d = box
    e = 3 * t - 2
    for s, ((xl, xh), (yl, yh)) in enumerate((((a, b), (c, d)), ((c, d), (a, b)))):

        def bound(n, lo, hi):
            prev = out.get((n, s), (lo, hi))
            p = (max(F(lo), prev[0]), min(F(hi), prev[1]))
            if p[0] > p[1]:
                raise EmptyBox("partition interval", n, s, p)
            out[n, s] = p
            return p

        budgets = {n: bound(n, 0, e + xh - yl) for n in ("A", "B", "C", "E")}
        other = sum(v[0] for v in budgets.values())
        zl, zh = bound("z", 0, (e + xh - yl - other) / (2 - xh))
        for n in budgets:
            budgets[n] = bound(
                n, 0, e + xh - yl - (2 - xh) * zl - other + budgets[n][0]
            )
        for n, k in [("O", 2), ("dup", 1)]:
            lim = (
                budgets["E"][1] / 2
                if n == "O"
                else min(budgets["A"][1], budgets["B"][1])
            )
            bound(n, 0, lim)
        bound("f", max(0, 1 - yh + zl), min(1, 1 - yl + zh))
        bound("L", (1 + yl + zl) / 2, (1 + yh + zh) / 2)
        A, B = budgets["A"], budgets["B"]
        bound(
            "a",
            max(0, yl * (1 - xh) + B[0] - A[1]),
            min(t, yh * (1 - xl) + B[1] - A[0]),
        )
        bound("b", max(0, xl * yl + 2 * A[0] - B[1]), min(t, xh * yh + 2 * A[1] - B[0]))
        bound("w", max(0, t - yh - A[1]), min(t, t - yl - A[0]))
        for pref, coord in [("alt_", "r"), ("gen0_next_", "p")]:
            if (pref + coord, s) not in out:
                continue
            pl, ph = out[pref + coord, s]
            zl, zh = out.get((pref + "z", s), (0, yh))
            bound(pref + "f", max(0, 1 - ph + zl), min(1, 1 - pl + zh))
    return out
