"""Verify the cost of the packing left by the component and triple constructions."""

from functools import lru_cache
import r2_stress as prev
import r3_stress as old
from r1_stress import bits, covered
from r4_check_rows import family_profile


@lru_cache(maxsize=256)
def cover_costs(graph):
    full = (1 << len(graph)) - 1
    costs = [len(graph) + 1] * (full + 1)
    for u in range(full + 1):
        reach = covered(graph, u)
        costs[reach] = min(costs[reach], u.bit_count())
    for i in range(len(graph)):
        for mask in range(full + 1):
            if not (mask >> i) & 1:
                costs[mask] = min(costs[mask], costs[mask | (1 << i)])
    return costs


def demand(G, R):
    v = G.G
    k = G.k
    full = G.full
    cost = cover_costs(v)
    from r4_check_slopes import demand as rank_slopes

    rank_slopes(v, R, cost[R])
    # Any minimum cover of the complementary demand can supply the initial centers.
    for q, savings in [
        (prev.isolated_pack(v, R), 0),
        (old.nested(v, R)[1], sum(old.nested(v, R)[0])),
    ]:
        pp = q.bit_count()
        f = cost[full ^ covered(v, q)]
        assert (
            2 * (pp + f - k)
            <= 2 * cost[full ^ R] + R.bit_count() + pp - 2 * k - savings
        )


def families(G, H, rows, cols, R, S, QX, QE, QY, slacks, typ, bad):
    weights = {}
    for Q in set(QX + QE + QY):
        profile, _ = family_profile(G, H, rows, cols, Q)
        weights[Q] = profile["z"] * G.k
    T = [sum(1 << g for g, v in enumerate(rows) if v & part) for part in H.parts]
    A = [cols[v] for v in bits(H.P)]
    for residual, source, packs, save in [
        (R, T, QE, [0] * len(R)),
        (R, T, QY, slacks),
        (S, A, QX, [0] * len(S)),
    ]:
        for mask, t, q, h in zip(residual, source, packs, save):
            assert (
                2 * weights[q]
                <= 2 * t.bit_count() + mask.bit_count() + q.bit_count() - 2 * G.k - h
            )
    p = H.u
    x = G.u
    I = sum(q.bit_count() for q in QX)
    B = 2 * sum(v[0] for v in typ) + sum(v[1] for v in typ) - p * (2 * G.k - x)
    du = sum(
        a + b - sum(bool(row & H.G[v]) for v in bits(H.P))
        for (a, b, _, _), row in zip(typ, rows)
    )
    assert 2 * sum(weights[q] for q in QX) + sum(bad) + du + p * x - I <= B
