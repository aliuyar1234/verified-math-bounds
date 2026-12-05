"""Sum packing-partition budgets over the actual extracted packings, retaining type moments."""

from fractions import Fraction as F
from r3_certificates import SLOPES


def add(m, g, r, x, y, T, mm):
    f = g("f")
    e = 3 * T - 2
    score = g("alt_a") + 2 * (y - g("alt_r"))

    def moment(i, j):
        return mm[i, j]

    bounds = {}
    opens = {}
    for tag, lam, R, J in [
        ("i", y, g("I"), g("J")),
        ("e", f, g("iso"), g("iso_degree")),
        ("Y", f, g("Y"), g("JY")),
    ]:
        ja = moment(tag, "a")
        jw = moment(tag, "w") + moment(tag, "O")
        v = lambda n: m.var("r4_family_" + tag + n, 0, lam.hi * (e + y.hi))
        B, C, E, z, du, O = [v(n) for n in ("B", "C", "E", "z", "du", "O")]
        m.equal(2 * B + C + E + (2 - y) * z, lam * (e + y) - (2 - y) * R + J)
        m.ge(B, du)
        m.ge(E, 2 * O)
        m.ge(R, z)
        A = (1 - y) * R + B - J
        m.ge(A, du)
        # Replacing a packing in G changes G's partition, while the H partition stays fixed.
        m.ge(lam * y + y * z + ja + C + O + du, 2 * lam * g("a"))
        Lmax = min(F(1), (1 + 2 * x.hi) / 2)
        m.ge(T * z + Lmax * C + 2 * (B - du) + x.hi * (du + O) / 2, R * score)
        outside = lam * T - R - A
        open_total = (2 - y) * R - 2 * J + B
        for K, c in SLOPES:
            m.ge(open_total + K * J, K * (1 - y / 2 - c * r("phi")) * R)
        bounds[tag] = open_total
        # Open mass in packed columns has two independent upper bounds.
        oa = m.var("r4_family_" + tag + "open_a", 0, lam.hi * g("a").hi)
        m.ge(y * R + du, ja + oa)
        if tag == "i":
            m.ge(y * T - g("alpha") - g("bm"), open_total)
            m.ge(y * g("a") - mm["a", "a"] - g("bva"), oa)
        elif tag == "e":
            m.ge(f * T - g("zw") - g("az") - g("P4"), open_total)
            m.ge(f * g("a") - g("az") - g("Pa4"), oa)
        else:
            m.ge(f * g("a") - g("az") - ja, oa)
        opens[tag] = oa
        available = outside - lam * g("a") + ja + oa
        m.ge(available, 0)
        for K, c in SLOPES:
            # (34) separately in every packing partition in the family.
            # Split the target products to avoid products of three unfixed quantities.
            target = K * (f - r("rhoW") / 2 - c * r("phiW"))
            m.ge(K * available + lam * g("w") - jw, target * (lam - R + z))
    return bounds, opens
