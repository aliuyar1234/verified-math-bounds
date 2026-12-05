"""Test the sharp overlap and low-frequency incidence lemmas at the individual graph rows."""

from fractions import Fraction as F
from r1_stress import bits
from r3_certificates import SLOPES


def verify(G, H, rows, typ, vals, rem, touch, bad, counts, phi, phiW, rW, extracted):
    l, k, p, s = H.k, G.k, H.u, len(H.parts)
    z = p + s - l
    T = F(sum(r.bit_count() for r in rows), k * l)
    price = 3 * T - 2 + F(p, l)
    low_tokens = [0] * len(rows)
    low_sets = []
    high_sets = []
    for group in extracted:
        low = 0
        for i in bits(group):
            if low_tokens[i] < z:
                low |= 1 << i
                low_tokens[i] += 1
        low_sets.append(low)
        high_sets.append(group ^ low)
    for i in range(len(rows)):
        # The closed projection onto H dominates H. One token in a neighboring row
        # can witness only one horizontally missed column of this fixed row.
        opens = sum(typ[v][3] for v in bits(G.G[i] ^ (1 << i)))
        misses = counts(rows[i])[5]
        assert (
            opens >= misses
            and opens + typ[i][3] >= l
            and opens + 2 * typ[i][3] >= 2 * l - p
        )
    for group in low_sets + high_sets:
        miss = sum(counts(rows[i])[5] for i in bits(group))
        tok = sum(typ[i][3] for i in bits(group))
        assert F(2 * miss + 3 * tok, k * l) <= price + (2 - F(p, l)) * F(
            group.bit_count(), k
        )
    for orig, aa, bb in zip(extracted, low_sets, high_sets):

        def price_numerator(mask):
            own = sum(typ[i][3] for i in bits(mask))
            nb = sum(
                sum(typ[v][3] for v in bits(G.G[i] ^ (1 << i))) for i in bits(mask)
            )
            return 2 * own + nb - (2 * l - p) * mask.bit_count()

        assert price_numerator(orig) == price_numerator(aa) + price_numerator(bb)
        assert price_numerator(aa) >= 0 and price_numerator(bb) >= 0
    # Cross-check the subcensuses before multiplying their defining equalities.
    # This includes the aggregates whose lifted products appear in the exact proof.
    from r3_bins import edges

    cuts = edges(6)
    cells = {}
    for i in range(len(rows)):
        cl = "a" if G.P >> i & 1 else "w" if G.W >> i & 1 else "b"
        level = next(j for j, hi in enumerate(cuts[1:]) if vals["p"][i] <= hi * l)
        cells.setdefault((cl, level), []).append(i)
    for vector in (
        low_tokens,
        [vals["i"][i] - low_tokens[i] for i in range(len(rows))],
        *[list(z) for z in zip(*typ)],
    ):
        total = sum(vector)
        subtotals = [sum(vector[i] for i in reg) for reg in cells.values()]
        for multiplier in (p, s, z, phi, phiW, rW):
            assert multiplier * total == sum(multiplier * v for v in subtotals)
    for source in (
        low_tokens,
        [vals["i"][i] - low_tokens[i] for i in range(len(rows))],
    ):
        for position in range(4):
            moment = sum(v * row[position] for v, row in zip(source, typ))
            assert moment == sum(
                sum(source[i] * typ[i][position] for i in reg) for reg in cells.values()
            )
    from r4_local_moments import RAW, ERRORS

    errors = {
        "C": [b + w - m for (_, b, w, _), m in zip(typ, rem)],
        "D": [r[1] - v for r, v in zip(typ, vals["b"])],
        "O": [r[2] - v for r, v in zip(typ, touch)],
        "B": bad,
        "L": [m - p for m, p in zip(rem, vals["p"])],
    }
    # Local moments must refer to the same rows on both sides of their sum.
    for h, u in enumerate(RAW):
        for v in RAW[h:] + ERRORS:
            a = vals[u]
            b = vals[v] if v in RAW else errors[v]
            assert sum(x * y for x, y in zip(a, b)) == sum(
                sum(a[i] * b[i] for i in reg) for reg in cells.values()
            )
    for i, (a, b, w, d) in enumerate(typ):
        U = vals["b"][i]
        v = touch[i]
        j = vals["i"][i]
        q = vals["p"][i]
        C = b + w - rem[i]
        O = w - v
        D = b - U
        cr = C + bad[i]
        assert a + U <= p and v + q <= s and 2 * v + j <= s + C
        assert j * (a + b) <= z * (a + b) + p * cr + (p - z) * D
        assert j * (2 * w + b) <= z * (2 * w + b) + s * cr + (p - z) * (C + 2 * O + D)

        # a*b <= L*ab/(a+b) plus the cap of ab/(a+b) times the shared excess.
        def check(cap, u, v, extra=0, cost=0):
            if not u + v:
                return
            assert u * v * (u + v) <= cap * u * v + cost * (u + v)
            # Every tangent used in the model follows from the same rational square.
            for theta in (F(1, 8), F(1, 2), F(7, 8)):
                assert u * v <= cap * (theta**2 * u + (1 - theta) ** 2 * v) + cost

        check(p, a, j)
        check(p, a, U)
        check(p, a, vals["v"][i])
        for key in ("p", "r", "s", "e", "Y"):
            check(s, v, vals[key][i])
        rate = F(2 * s * p, 2 * s + p) if 2 * s + p else 0
        for key in ("i", "v"):
            check(s, 2 * v, vals[key][i], C, rate * C)
        check(l + z, a, 2 * q, D + O, p * (D + O))
        lo = low_tokens[i]
        hi = j - lo
        assert lo == min(j, z) and hi <= cr and (not hi or a + hi <= p - z)
        for mass, cap in [(lo, z), (hi, p - z)]:
            assert mass * (a + b) <= p * mass + cap * D
            assert mass * (2 * w + b) <= s * mass + cap * (C + O)
            assert 2 * mass * d <= (l + p + z) * mass + cap * (C + O + D)
            for K, c in SLOPES:
                assert (
                    mass * (counts(rows[i])[5] + K * d)
                    >= K * (l - F(p, 2) - c * phi) * mass
                )
                assert (
                    mass * (counts(rows[i])[6] + K * (b + w))
                    >= K * (s - F(rW, 2) - c * phiW) * mass
                )
