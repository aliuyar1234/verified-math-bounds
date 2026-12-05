"""Price the rank-three and rank-four cores and their positive differences in each bin."""

from collections import defaultdict
from fractions import Fraction as F
from r2_certificates import Expr
from r3_certificates import SLOPES
from r4_select import index


def add(m, bins):
    ix = defaultdict(list)
    for i, n in enumerate(m.names):
        ix[n].append(i)

    def get(n, s):
        i = index(ix, n, s)
        return Expr(m, {i: F(1)}, *m.bounds[i])

    T = Expr(m, {0: F(1)}, *m.bounds[0])
    for s in (0, 1):
        p = get("x" if s else "y", 0)
        g = lambda n: get(n, s)
        r = lambda n: get(n, 1 - s)
        f = g("f")
        reg = defaultdict(list)
        for cl in "abw":
            for j in range(bins + 1):
                st = f"bin_{cl}{j}_"
                h = lambda n: g(st + n)
                v = lambda n: g("r4_" + st + n)
                rem = h("b") + h("w") - h("C")
                low = (
                    rem - h("loss"),
                    *[v("P" + k) for k in "abw"],
                    v("corefull"),
                    v("corew"),
                )
                survivor = (
                    v("Y"),
                    *[v("Y" + k) for k in "abw"],
                    v("Yfull"),
                    v("YWmiss"),
                )
                for q in (3, 4):
                    save = lambda n, hi: m.var("r4_deep_" + st + str(q) + n, 0, hi)
                    mass = save("S", rem.hi)
                    m.ge(rem, mass)
                    tok = [save(k, f.hi * h(k).hi) for k in "abw"]
                    full = save("F", q * T.hi)
                    W = save("W", q * T.hi)
                    now = (mass, *tok, full, W)
                    for key, u in zip(("S", "a", "b", "w", "F", "W"), now):
                        reg[q, key].append(u)
                    zero = (0,) * 6
                    for base in (zero, low, survivor) if q == 3 else (zero, low):
                        u, a, b, w, Fm, Wm = [d - v for d, v in zip(now, base)]
                        for d in (u, a, b, w, Fm, Wm):
                            m.ge(d, 0)
                        m.ge(Fm, Wm)
                        m.ge(Fm + a + b + w, u)
                        m.ge(Wm + b + w, f * u)
                        for K, c in SLOPES:
                            m.ge(
                                Fm + K * (a + b + w), K * (1 - p / 2 - c * r("phi")) * u
                            )
                            m.ge(
                                Wm + K * (b + w),
                                K * (f - r("rhoW") / 2 - c * r("phiW")) * u,
                            )
                        m.ge(p * u + f * h("dup"), a + b)
                        m.ge(f * u + f * (h("C") + h("O")), 2 * w + b)
                    low = now
        for q in (3, 4):
            m.equal(sum(reg[q, "S"]), g("S" + str(q)))
            for k in "abw":
                m.equal(sum(reg[q, k]), g("P" + k + str(q)))
            Vd = g("az") + g("r4_moment_bw") + g("r4_moment_wD") + g("zw")
            m.ge(
                q * f * T - q * Vd - (q - 1) * g("iso_degree") - g("P" + str(q)),
                sum(reg[q, "F"]),
            )
            m.ge(
                q * f * g("w") - q * g("zw") - (q - 1) * g("iso_w") - g("Pw" + str(q)),
                sum(reg[q, "W"]),
            )
            for token in ("F", "W"):
                R = reg[q, token]
                demand = lambda c: sum(
                    R["abw".index(c) * (bins + 1) : ("abw".index(c) + 1) * (bins + 1)]
                )

                def supply(c):
                    off = "abw".index(c) * (bins + 1)
                    ids = range(off, off + bins + 1)
                    types = "abw" if token == "F" else "w"
                    count = sum(
                        g(f"bin_{c}{k}_" + u) for k in range(bins + 1) for u in types
                    )
                    return (
                        q * f * count
                        - q * sum(g(f"bin_{c}{k}_zw") for k in range(bins + 1))
                        - sum(reg[q, u][i] for i in ids for u in types)
                    )

                m.ge(supply("b"), demand("a"))
                m.ge(supply("b") + supply("w"), demand("a") + demand("w"))
    return m
