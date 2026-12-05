"""Charge a replacement packing's covering surplus to the construction that produced it."""

from collections import defaultdict
from fractions import Fraction as F
from r2_certificates import Expr


def add(m, T, depth=0):
    ix = defaultdict(list)
    for i, n in enumerate(m.names):
        ix[n].append(i)

    def get(n, s=0):
        i = ix[n][s]
        return Expr(m, {i: F(1)}, *m.bounds[i])

    big = "r4_family_iz" in ix
    for s in (0, 1):
        g = lambda n: get(n, s)
        r = lambda n: get(n, 1 - s)
        X = get("y" if s else "x")
        f = g("f")
        if big:
            for tag, slack in [
                ("i", g("B") - g("F0") - g("dup")),
                ("e", g("E") - 2 * g("O") - f * X + g("iso")),
                ("Y", g("E") - 2 * g("O") - f * X + g("Y") - g("savings")),
            ]:
                m.ge(slack, 2 * g("r4_family_" + tag + "z"))
            bad = sum(g(n) for n in ix if n.startswith("bin_") and n.endswith("_bad"))
            m.ge(g("B") - g("F0") - g("dup") - bad, 2 * g("r4_family_iz"))
        if "gen0_next_z" in ix:
            p = g("alt_r")
            F0 = p * X - g("scored_I")
            m.ge(g("alt_B") - g("alt_dup") - F0, 2 * p * r("gen0_next_z"))
    return m
