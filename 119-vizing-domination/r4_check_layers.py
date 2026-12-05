"""Evaluate the directional rectangle inequalities on nested actual demands."""

from fractions import Fraction as F
from functools import lru_cache
import r3_stress as old
import r2_stress as prev
from r1_stress import bits, covered
from r3_certificates import SLOPES
from r4_check_rows import split_centers


@lru_cache(maxsize=256)
def layers(factor, levels):
    graph = factor.G
    R = factor.full
    allowed = R
    out = []
    for i in range(levels + 1):
        if i == 0:
            P = factor.P
            cover = factor.k
            mu = factor.mu
        else:
            P = (R & -R) if factor.u == 1 else old.optimum_integer(graph, R, True)
            if i == 1:
                cover = len(factor.parts)
            elif len(graph) > 35:
                cover = split_centers(graph, R).bit_count()
            else:
                cover = old.optimum_integer(graph, R).bit_count()
            mu = tuple(v / 2 for v in prev.fractional(graph, R, 2))
        out.append((R, allowed, cover, P.bit_count(), mu))
        R &= ~covered(graph, P)
        allowed &= ~P
    return out


def check(g, h, rows, cols, levels=5):
    def moment(v, entries, selected):
        return sum(
            (a * (cols & selected).bit_count() for a, cols in zip(v, entries) if a),
            F(0),
        )

    def missed(v, entries, mask, graph):
        cached = {
            row: (mask & ~covered(graph, row)).bit_count() for row in set(entries)
        }
        return sum(a * cached[row] for a, row in zip(v, entries) if a)

    gg, hh = layers(g, levels), layers(h, levels)
    for F0, F1, rr, graph0, graph1, ls, rs in [
        (g, h, rows, g.G, h.G, gg, hh),
        (h, g, cols, h.G, g.G, hh, gg),
    ]:
        for index, (mask, ownplus, _, _, _) in enumerate(ls[:-1]):
            P = (
                F0.P
                if index == 0
                else (mask & -mask)
                if F0.u == 1
                else old.optimum_integer(graph0, mask, True)
            )
            if not P:
                continue
            residual = ls[1][2] if index == 0 else F0.k - P.bit_count()
            for E, Eplus, cover, packing, weight in rs:
                own = sum((rr[v] & Eplus).bit_count() for v in bits(P))
                ownE = sum((rr[v] & E).bit_count() for v in bits(P))
                tot = sum((r & Eplus).bit_count() for r in rr)
                totE = sum((r & E).bit_count() for r in rr)
                opened = sum(
                    (Eplus & ~covered(graph1, rr[v])).bit_count() for v in bits(P)
                )
                for K, c in SLOPES:
                    assert (
                        K * (tot - own - opened) + totE - ownE
                        >= K * (cover - F(packing, 2) - c * sum(weight)) * residual
                    )
    for A, NA, f, p, mu in gg:
        if not A:
            continue
        for B, NB, k, q, nu in hh:
            if not B:
                continue
            s, ss = sum(mu), sum(nu)
            tv = sum((rows[v] & B).bit_count() for v in bits(NA))
            th = sum((rows[v] & NB).bit_count() for v in bits(A))
            own, own2 = moment(mu, rows, NB), moment(nu, cols, NA)
            n, n2 = moment(mu, rows, B), moment(nu, cols, A)
            cache = {row: sum(nu[j] for j in bits(row)) for row in set(rows)}
            corr = sum(v * cache[row] for v, row in zip(mu, rows) if v)
            U, V = missed(mu, rows, B, h.G), missed(nu, cols, A, g.G)
            assert U <= tv - n and V <= th - n2 and 2 * corr <= min(n, n2)
            assert 2 * s * ss + tv + th - 2 * (own + own2) - n - n2 + 2 * corr >= U + V
            for K, c in SLOPES:
                assert U + K * own >= K * (k - F(q, 2) - c * ss) * s
                assert V + K * own2 >= K * (f - F(p, 2) - c * s) * ss
