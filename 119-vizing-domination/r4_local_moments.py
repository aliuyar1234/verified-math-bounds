"""Distribute existing row moments and error budgets among their actual carrier bins."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from r2_certificates import Expr
from r3_bins import edges
from r4_select import index

RAW = "abwpiY"
ERRORS = "CDOBL"


def add(m, bins):
    ix = defaultdict(list)
    for i, n in enumerate(m.names):
        ix[n].append(i)

    def get(n, s):
        i = index(ix, n, s)
        return Expr(m, {i: F(1)}, *m.bounds[i])

    for s in (0, 1):
        g = lambda n: get(n, s)
        P = get("x" if s else "y", 0)
        f = g("f")
        z = g("z")
        sums = defaultdict(list)
        for cl in "abw":
            for j in range(bins + 1):
                st = f"bin_{cl}{j}_"
                h = lambda n: g(st + n)
                v = lambda n: g("r4_" + st + n)
                lo, hi = edges(bins)[j : j + 2]
                mass = {
                    "a": h("a"),
                    "b": h("b") - h("dup"),
                    "w": h("w") - h("O"),
                    "p": h("b") + h("w") - h("C") - h("loss"),
                    "i": h("inc"),
                    "Y": v("Y"),
                }
                cost = dict(C=h("C"), D=h("dup"), O=h("O"), B=h("bad"), L=h("loss"))
                cap = {
                    k: P.hi if k in "abi" else min(hi, f.hi) if k == "p" else f.hi
                    for k in RAW
                }
                mm = {}
                for u in RAW:
                    for b in RAW + ERRORS:
                        if (b, u) in mm:
                            mm[u, b] = mm[b, u]
                            continue
                        if b in RAW:
                            upper = min(cap[u] * mass[b].hi, cap[b] * mass[u].hi)
                        else:
                            upper = cap[u] * cost[b].hi
                        r = m.var("r4_local_" + st + u + b, 0, upper)
                        mm[u, b] = r
                        sums[u, b].append(r)
                        if b in RAW:
                            m.ge(cap[u] * mass[b], r)
                            m.ge(cap[b] * mass[u], r)
                        else:
                            m.ge(cap[u] * cost[b], r)
                for u, U in mass.items():
                    q = lambda b: mm[u, b]
                    m.ge(f * U + q("C"), 2 * q("w") + q("b") + q("O") + q("D"))
                    m.ge(q("i"), q("B"))
                    m.ge(P * U, q("a") + q("b"))
                    m.ge(f * U, q("w") + q("p"))
                    m.ge(f * U, q("w") + q("Y"))
                    m.ge(q("b"), q("i"))
                    m.ge(z * U + q("C") + q("B"), q("i"))
                    m.ge(q("p") + q("L"), q("Y"))
                    m.equal(q("p") + q("C") + q("L"), q("b") + q("w") + q("D") + q("O"))
                    m.ge((1 + z) * U + q("D") + q("O"), q("a") + 2 * q("p"))
                    m.ge(q("p"), lo * U)
                    m.ge(hi * U, q("p"))
                    if cl == "a" or j:
                        for k in (F(1, 12), F(1, 6), F(1, 3), F(1, 2)):
                            m.ge(q(u) + k * k * h("N"), 2 * k * U)
                for u, n in [("i", "inc"), ("p", "P"), ("Y", "Y")]:
                    for k, err in [("a", None), ("b", "D"), ("w", "O")]:
                        actual = h("inc" + k) if u == "i" else v(n + k)
                        m.equal(actual, mm[u, k] + (mm[u, err] if err else 0))
                m.equal(h("zw"), mm["w", "w"] + mm["w", "O"])
                for a, b in combinations(RAW, 2):
                    for k in (F(1, 4), F(1, 2), F(1), F(2), F(4)):
                        m.ge(mm[a, a] + k * k * mm[b, b], 2 * k * mm[a, b])
                for a, b, c in combinations(RAW, 3):
                    diag = mm[a, a] + mm[b, b] + mm[c, c]
                    for sign1, sign2 in ((1, -1), (-1, 1), (-1, -1)):
                        m.ge(
                            diag
                            + 2 * sign1 * mm[a, b]
                            + 2 * sign2 * mm[a, c]
                            + 2 * sign1 * sign2 * mm[b, c],
                            0,
                        )
        for (u, b), pieces in sums.items():
            n = "r4_moment_" + u + b
            if n not in ix:
                n = "r4_moment_" + b + u
            m.equal(sum(pieces), g(n))
    return m
