"""Separate scarce high-frequency incidences from the low-frequency part of each row."""

from collections import defaultdict
from fractions import Fraction as F
from r2_certificates import Expr
from r4_select import index
from r3_certificates import SLOPES
from r3_bins import edges


def add(m, bins=2, partitions=False):
    ix = defaultdict(list)
    for i, n in enumerate(m.names):
        ix[n].append(i)

    def get(n, s):
        i = index(ix, n, s)
        return Expr(m, {i: F(1)}, *m.bounds[i])

    for s in (0, 1):
        g = lambda n: get(n, s)
        r = lambda n: get(n, 1 - s)
        p = get("x" if s else "y", 0)
        f, z = g("f"), g("z")
        L = g("L")
        budgets = {"i": [], "e": [], "Y": []}

        def share_price(tag, mass, own, miss):
            v = m.var("r4_partition_cost_" + tag, 0, g("r4_family_" + tag + "B").hi)
            m.ge(v + (2 - p) * mass, miss + 2 * own)
            m.ge(v + (1 - p) * mass, own)
            budgets[tag].append(v)

        for cl in "abw":
            for j in range(bins + 1):
                stem = f"bin_{cl}{j}_"
                h = lambda n: g(stem + n)
                v = lambda n: g("r4_" + stem + n)
                a, b, w, C, O, D, I, bad, ja, jb, jw = map(
                    h,
                    (
                        "a",
                        "b",
                        "w",
                        "C",
                        "O",
                        "dup",
                        "inc",
                        "bad",
                        "inca",
                        "incb",
                        "incw",
                    ),
                )
                cr = C + bad
                m.ge(z * (a + b) + p * cr + (p - z) * D, ja + jb)
                m.ge(z * (2 * w + b) + f * cr + (p - z) * (C + 2 * O + D), 2 * jw + jb)
                # The overlap estimate can charge the excess to the same bad-and-credit budget.
                for k in (F(1, 4), F(1, 2), F(3, 4)):
                    m.ge(z * a + (p - z) * (k * k * a + (1 - k) ** 2 * cr), ja)
                H = m.var("r4_excess_mass", 0, min(I.hi, cr.hi))
                B = I - H
                m.ge(B, 0)
                m.ge(cr, H)
                if cl == "a" or j:
                    m.ge(z * h("N"), B)
                own = [
                    m.var("r4_excess_low_" + k, 0, z.hi * t.hi)
                    for k, t in zip("abw", (a, b, w))
                ]
                for small, both, tok in zip(own, (ja, jb, jw), (a, b, w)):
                    m.ge(both, small)
                    m.ge(z * tok, small)
                    m.ge((p - z) * tok, both - small)
                for k, (mass, mom, cap) in enumerate(
                    [
                        (B, own, z),
                        (H, [q - u for q, u in zip((ja, jb, jw), own)], p - z),
                    ]
                ):
                    va, vb, vw = mom
                    full = sum(mom)
                    local = vb + vw
                    m.ge(p * mass + cap * D, va + vb)
                    m.ge(f * mass + cap * (C + O), 2 * vw + vb)
                    m.ge(f * mass + cap * O, vw)
                    m.ge(L * mass + cap * (C + O + D) / 2, full)
                    if k:
                        m.ge((p - z) * mass, va)
                    if partitions:
                        lo, hi = edges(bins)[j : j + 2]
                        m.ge(local, lo * mass)
                        m.ge(hi * mass + cap * (C + h("loss")), local)
                        m.ge((f - lo) * mass + cap * O, vw)
                        if k:
                            for theta in (F(1, 4), F(1, 2), F(3, 4)):
                                m.ge(
                                    (p - z)
                                    * (theta * theta * a + (1 - theta) ** 2 * mass),
                                    va,
                                )
                    for key, req, rho, opp, used in [
                        ("full", 1, p, r("phi"), full),
                        ("w", f, r("rhoW"), r("phiW"), local),
                    ]:
                        miss = m.var("r4_excess_miss", 0, v("inc" + key).hi)
                        if partitions and key == "full":
                            share_price("i", mass, full, miss)
                        if k == 0:
                            if key == "full":
                                low_full = miss
                            else:
                                low_w = miss
                        else:
                            m.ge(
                                v("inc" + key),
                                (low_full if key == "full" else low_w) + miss,
                            )
                        for K, c in SLOPES:
                            m.ge(miss + K * used, K * (req - rho / 2 - c * opp) * mass)
                for tag in ("e", "Y") if partitions else ():
                    share_price(
                        tag, v(tag), sum(v(tag + k) for k in "abw"), v(tag + "full")
                    )
        if partitions:
            for tag, vals in budgets.items():
                m.ge(g("r4_family_" + tag + "B"), sum(vals))
    return m
