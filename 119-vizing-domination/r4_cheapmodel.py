"""Small exact relaxation with consistent packing-price and incidence products."""

from fractions import Fraction as F
from collections import defaultdict
from r3_certificates import make as base
from r4_small import add_prices
from r4_exchange import add as exchange
from r4_excess_global import add as excess
from r4_identities import add as identities
from r2_certificates import Expr
from r4_select import index


def make(b, t, ref):
    m = base(b, t, ref, t, True, bins=0, layers=2, scored=True, generations=1)
    add_prices(m, t, extended=True)
    exchange(m, t)
    excess(m, t)
    ix = defaultdict(list)
    for i, n in enumerate(m.names):
        ix[n].append(i)
    for s in (0, 1):

        def get(n, side):
            i = index(ix, n, side)
            return Expr(m, {i: F(1)}, *m.bounds[i])

        g = lambda n: get(n, s)
        p = get("x" if s else "y", 0)
        f = g("f")
        I = g("I")
        a = g("a")
        w = g("w")
        O = g("O")
        for h in (F(1, 4), F(1, 2), F(3, 4)):
            m.ge(p * (h * h * a + (1 - h) ** 2 * I), g("inc_a"))
            m.ge(p * (h * h * a + (1 - h) ** 2 * g("bs")), g("bva"))
            for tag in ("", "3", "4"):
                m.ge(
                    f * (h * h * (w - O) + (1 - h) ** 2 * g("S" + tag)) + f * O,
                    g("Pw" + tag),
                )
            m.ge(f * (h * h * (w - O) + (1 - h) ** 2 * g("iso")) + f * O, g("iso_w"))
    return identities(m, t, 0, global_only=True)
