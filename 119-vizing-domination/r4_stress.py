#!/usr/bin/env -S uv run --script
# /// script
# requires-python = "==3.13.13"
# dependencies = ["networkx==3.7", "numpy==2.5.5", "scipy==1.18.1", "highspy==1.16.1"]
# ///
"""Check round-four claims on actual finite graphs using integers and fractions."""

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import lru_cache
import random
import networkx as nx
import r1_stress as base
import r2_stress as prev
import r3_stress as old
from r1_stress import bits, covered, trans, union
from r3_certificates import SLOPES


def frequency(sets, n):
    out = [0] * n
    for mask in sets:
        for g in bits(mask):
            out[g] += 1
    return out


def orientation(G, H, rows, cols, capture=0):
    n = len(rows)
    l = H.k
    r = H.u
    s = len(H.parts)
    z = r + s - l
    projected = [
        union(1 << g for g, v in enumerate(rows) if v & part) for part in H.parts
    ]
    residual = [G.full ^ covered(G.G, T) for T in projected]
    centers = list(bits(H.P))
    packs = [G.full ^ covered(G.G, cols[h]) for h in centers]
    X = [prev.isolated_pack(G.G, R) for R in packs]
    Y = [prev.isolated_pack(G.G, R) for R in residual]
    j, eta, block, rem, touch = [
        frequency(v, n) for v in (X, Y, packs, residual, projected)
    ]
    bad = frequency(
        [
            union(1 << g for g in bits(S) if H.G[h] & ~covered(H.G, rows[g]))
            for S, h in zip(X, centers)
        ],
        n,
    )
    W = H.W

    @lru_cache(None)
    def counts(row):
        a = (row & H.P).bit_count()
        w = (row & W).bit_count()
        d = row.bit_count()
        b = d - a - w
        du = a + b - sum(bool(row & H.G[h]) for h in centers)
        miss = H.full ^ covered(H.G, row)
        return a, b, w, d, du, miss.bit_count(), (miss & W).bit_count()

    rW = old.restricted_pack(H.G, H.P, r).bit_count()
    phi = H.phi * l
    phiW = (
        old.local_phi(H.G, W) if len(H.G) < 40 else sum(prev.fractional(H.G, W, 2)) / 2
    )
    for g, row in enumerate(rows):
        a, b, w, d, du, miss, missW = counts(row)
        C = b + w - rem[g]
        o = w - touch[g]
        c = C + bad[g]
        J = j[g]
        assert 0 <= z <= r and min(du, C, o) >= 0
        assert J <= z + c and J <= r and a + J <= r
        assert J * w <= s * J + r * o
        assert J * a <= z * a + r * c
        assert J * b <= z * b + r * c + (r - z) * du
        assert J * w <= z * w + s * c + (r - z) * o
        assert 2 * J * d <= 2 * z * d + (s + 2 * r) * c + r * (o + du)
        opened = G.G[g] ^ (1 << g)
        assert sum(j[v] for v in bits(opened)) <= r - a - block[g]
        assert sum(eta[v] for v in bits(opened)) <= s - touch[g] - rem[g]
        assert j[g] <= block[g] and eta[g] <= rem[g]
        assert miss - missW >= max(r - a - (b - du), r - z - a - C)
        for K, cost in SLOPES:
            assert miss + K * d >= K * (l - F(r, 2) - cost * phi)
            assert missW + K * (b + w) >= K * (s - F(rW, 2) - cost * phiW)
    from r4_check_rows import verify

    physical = verify(
        G,
        H,
        rows,
        cols,
        residual,
        packs,
        X,
        Y,
        j,
        eta,
        block,
        rem,
        touch,
        bad,
        counts,
        phi,
        phiW,
        rW,
        capture,
    )
    return physical if capture else n


def check(g, h, rows):
    cols = trans(rows, len(h.G))
    assert all(
        covered(h.G, row) | union(rows[j] for j in bits(g.G[i])) == h.full
        for i, row in enumerate(rows)
    )
    from r4_check_layers import check as check_layers

    check_layers(g, h, rows, cols)
    return orientation(g, h, rows, cols) + orientation(h, g, cols, rows)


def atlas(job):
    base.opt = old.optimum_integer
    gs = nx.graph_atlas_g()
    partners = [
        prev.Factor(base.masks(h)) for h in (nx.path_graph(3), nx.cycle_graph(4))
    ]
    factors = demands = 0
    for i in range(job, min(job + 48, len(gs))):
        graph = gs[i]
        if not len(graph):
            continue
        g = prev.Factor(base.masks(graph))
        h = partners[i % 2]
        factors += 1
        check(g, h, base.make_D(g.G, h.G, random.Random(119 + i), "greedy"))
        for R in range(1 << len(graph)):
            from r4_check_exchange import demand

            demand(g, R)
            X = prev.isolated_pack(g.G, R)
            for v, nb in enumerate(g.G):
                assert ((nb ^ (1 << v)) & X).bit_count() <= int(not (R >> v) & 1)
            demands += 1
    return factors, demands


def small(i):
    old.check = check
    return old.small_chunk(i)


def named(i):
    old.check = check
    return old.named_chunk(i)


def main():
    base.opt = old.optimum_integer
    with ProcessPoolExecutor(5) as pool:
        counts = list(pool.map(atlas, range(0, 1253, 48)))
        counts = tuple(map(sum, zip(*counts)))
        assert counts == (1252, 144922)
        print("atlas factors, all demand subsets", *counts, flush=True)
        counts = tuple(map(sum, zip(*pool.map(small, range(18)))))
        assert counts == (171, 2530)
        print("optimal products, exhaustive dominating sets", *counts, flush=True)
        count = sum(pool.map(named, range(14)))
        assert count == 210
        print("named families 14, seeded product dominating sets", count, flush=True)
    old.check = prev.check = check
    for m, arity in [(5, 2), (8, 2), (9, 3)]:
        print("split square", m, arity, *prev.hard(m, arity), flush=True)
    for n in (1, 2):
        print("Fano blocks", n, *old.fano_blocks(n), flush=True)
    replayed = different = 0
    for i in range(36):
        rng = random.Random(12400 + i)
        gs = [
            prev.Factor(base.masks(nx.gnp_random_graph(6 + i % 4, p, seed=rng)))
            for p in (0.28, 0.58)
        ]
        g, h = gs
        check(g, h, base.make_D(g.G, h.G, rng, "delete"))
        if i < 12:
            from r4_check_wiring import verify

            rows = base.make_D(g.G, h.G, rng, "greedy")
            cols = trans(rows, len(h.G))
            bins = 12 if i == 0 else 2 if i % 2 else 6
            first = orientation(g, h, rows, cols, bins)
            second = orientation(h, g, cols, rows, bins)
            n, d = verify(first, second, F(g.u, g.k), F(h.u, h.k), bins)
            replayed += n
            different += d
    assert different > 0
    print(
        "12 two-orientation model replays, exact inequalities",
        replayed,
        "distinct own-token and missed-column counts",
        different,
        flush=True,
    )
    print("36 seeded random products, all checks passed", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
