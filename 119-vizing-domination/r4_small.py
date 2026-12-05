"""A small relaxation retaining only the packing-price and disjoint-direction additions."""

from collections import defaultdict
from fractions import Fraction as F
import r2_certificates as r2
from r3_certificates import SLOPES
from r2_certificates import Expr


def add_prices(m, T, extended=False):
    ix = defaultdict(list)
    for i, n in enumerate(m.names):
        ix[n].append(i)

    def get(n, s=0):
        i = ix[n][s]
        return Expr(m, {i: F(1)}, *m.bounds[i])

    x, y = get("x"), get("y")
    sides = []
    e = 3 * T - 2
    for s, (X, Y) in enumerate(((x, y), (y, x))):
        g = lambda n: get(n, s)
        r = lambda n: get(n, 1 - s)
        miss = m.var("r4_price_mu_miss", 0, T)
        for K, c in SLOPES:
            h = K * (1 - Y / 2 - c * r("phi"))
            m.ge(miss + K * g("mu"), h * g("phi"))
        m.ge(T - g("mu"), miss)
        sides.append(miss)

        def cut(R, J, lam):
            for K, c in SLOPES:
                h = K * (1 - Y / 2 - c * r("phi"))
                m.ge((2 * K - 3) * J + (e + Y) * lam, (2 * h - (2 - Y)) * R)

        cut(X, r("a"), 1)
        cut(g("I"), g("J"), Y)
        cut(g("Y"), g("JY"), g("f"))
        cut(r("alt_r"), r("alt_a"), 1)
        # B is exactly the surplus in the two-row packing count. Retain all other
        # costs in the identity when the chosen packing has its own known census.
        for prefix, P, A in [("", X, r("a")), ("alt_", r("alt_r"), r("alt_a"))]:
            for K, c in SLOPES:
                h = K * (1 - Y / 2 - c * r("phi"))
                m.ge(r(prefix + "b") + K * A, h * P)
        if extended:
            cut(g("iso"), g("iso_degree"), g("f"))
            for target, P in [
                ("scored_", g("alt_r")),
                ("gen0_scored_", g("gen0_next_p")),
            ]:
                cut(g(target + "I"), g(target + "J"), P)
            if "layer_pack2" in ix:
                j = 1
                while "layer_p" + str(j) + "_p0" in ix:
                    p = g("rhoW") if j == 1 else g("layer_pack" + str(j))
                    tags = [n for n in ix if n.startswith("layer_p" + str(j) + "_")]
                    a = sum(
                        get(
                            n
                            if s == 0
                            else "layer_" + n.split("_")[2] + "_" + n.split("_")[1]
                        )
                        for n in tags
                    )
                    cut(p, a, 1)
                    j += 1
    co = m.var("r4_price_corr", 0, T / 4)
    for s in (0, 1):
        m.ge(get("mu", s) / 2, co)
    m.ge(
        T + get("phi") * get("phi", 1) - F(3, 2) * (get("mu") + get("mu", 1)) + co,
        sum(sides) / 2,
    )
    return m


def make(box, T, ref=None):
    return add_prices(r2.make(box, T, ref, T), T)
