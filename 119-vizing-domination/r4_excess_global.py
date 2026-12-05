"""Global consequences of separating the low- and high-frequency survivors."""

from collections import defaultdict
from fractions import Fraction as F
from r2_certificates import Expr
from r4_select import index
from r3_certificates import SLOPES


def add(m, T):
    ix = defaultdict(list)
    for i, n in enumerate(m.names):
        ix[n].append(i)

    def get(n, s):
        i = index(ix, n, s)
        return Expr(m, {i: F(1)}, *m.bounds[i])

    for s in (0, 1):
        g = lambda n: get(n, s)
        r = lambda n: get(n, 1 - s)
        X = get("y" if s else "x", 0)
        Y = get("x" if s else "y", 0)
        e = 3 * T - 2
        for pref, tag, pn in [
            ("", "", None),
            ("alt_", "scored_", "r"),
            ("gen0_next_", "gen0_scored_", "p"),
        ]:
            if tag + "I" not in ix:
                continue
            base = lambda k: g(pref + k)
            p = Y if pn is None else base(pn)
            I, J = g(tag + "I"), g(tag + "J")
            a, b, w, C, B, A, z, O, du, f = map(
                base, ("a", "b", "w", "C", "B", "A", "z", "O", "dup", "f")
            )
            L = (1 + p + z) / 2
            short = X * p - I
            low = m.var("r4_bg_mass", 0, I.hi)
            hi = I - low
            m.ge(hi, 0)
            m.ge(C + B - short - du, hi)
            m.ge(C + 2 * A, hi)
            if not tag and "r4_family_iz" in ix:
                m.ge(C + B - short - du - 2 * g("r4_family_iz"), hi)
            jl = m.var("r4_bg_cost", 0, min(J.hi, z.hi * T))
            jh = J - jl
            m.ge(jh, 0)
            m.ge(z * T, jl)
            U0 = m.var("r4_bg_open", 0, p.hi * T)
            U1 = m.var("r4_bg_open", 0, p.hi * T)
            budget = p * T - J
            if tag + "alpha" in ix:
                budget -= g(tag + "alpha")
            if not tag and "bm" in ix:
                budget += J - g("bm")
            m.ge(budget, U0 + U1)
            for R, D, cap, U in [(low, jl, z, U0), (hi, jh, p - z, U1)]:
                m.ge(L * R + cap * (C + O + du) / 2, D)
                # The actual open-neighborhood tokens of any one packing satisfy the price budget.
                m.ge(p * (e + Y) + (2 - Y) * R, 2 * U + 3 * D)
                for K, c in SLOPES:
                    h = K * (1 - Y / 2 - c * r("phi"))
                    m.ge(U + K * D, h * R)
            # Original census: its center/open moments cannot charge the bad budget twice.
            if not tag and "inc_a" in ix:
                m.ge(
                    z * (a + b) + p * (C + B - short - du) + (p - z) * du,
                    g("inc_a") + g("inc_b"),
                )
    return m
