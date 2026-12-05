# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy==2.5.5", "scipy==1.18.1", "python-flint==0.9.0"]
# ///
"""Integrate real profiles directly, independently of SDP and dual-witness code."""

from fractions import Fraction as F
from math import gcd, comb
from time import monotonic
from r1_stress import profiles, haugland


def check(ok, name):
    if not ok:
        raise ValueError(name)


def smoothed(values, n):
    # The unsmoothed correlation is a piecewise-linear interpolant of exact knots.
    m = len(values)
    dx = F(2, m)
    peak = []
    for k in range(-m, m + 1):
        peak.append(
            dx
            * sum(
                values[i] * (1 - values[i + k])
                for i in range(max(0, -k), min(m, m - k))
            )
        )

    def corr(x):
        t = x / dx + m
        k = t // 1
        if k < 0 or k >= 2 * m:
            return F(0)
        return peak[k] * (k + 1 - t) + peak[k + 1] * (t - k)

    delta = F(2, n)

    def tent(j):
        a, b, c = (j - 1) * delta, j * delta, (j + 1) * delta
        nodes = sorted({a, b, c} | {k * dx for k in range(-m, m + 1) if a < k * dx < c})

        def prod(x):
            return corr(x) * (1 - abs(x - b) / delta) / delta

        return sum(
            (y - x) * (prod(x) + 4 * prod((x + y) / 2) + prod(y)) / 6
            for x, y in zip(nodes, nodes[1:])
        )

    return [tent(j) for j in range(-n, n + 1)], max(peak)


def offset(values, n):
    m = len(values)
    spin = [2 * v - 1 for v in values]
    pref = [F(0)]
    for v in spin:
        pref.append(pref[-1] + v * F(n, m))

    def primitive(x):
        x = max(F(0), min(F(n), x))
        k = x * m // n
        return pref[k] + (x - F(k * n, m)) * spin[k] if k < m else pref[-1]

    units = m // gcd(m, n)
    H = []
    Q = []
    cell = []
    for k in range(units + 1):
        u = F(k, units)
        z = [primitive(i + 1 - u) - primitive(i - u) for i in range(n + 1)]
        H.append(sum(F(-2 * (2 * i + 1 - n), n * n) * w for i, w in enumerate(z)))
        Q.append([z[0] + z[-1]] + z[1:-1])
        cell.append(z)

    def square(y):
        return sum((a * a + a * b + b * b) / 3 for a, b in zip(y, y[1:])) / units

    eh = sum((a + b) / 2 for a, b in zip(H, H[1:])) / units
    z = 1 - sum(square(y) for y in zip(*Q)) / n
    var = square(H) - eh**2
    check(var <= z * z / (3 * n * n), "sharp variance")
    for cuts in (1, 3, 7):
        k = min(cuts - 1, z * cuts // 1)
        lo, hi = F(k, cuts), F(k + 1, cuts)
        check(var <= ((lo + hi) * z - lo * hi) / (3 * n * n), "variance secant")

    def measure(v):
        return square(v)

    series = list(zip(*cell))
    deficits = [1 - measure(v) for v in series]
    for i in range(1, n):
        for j in range(i + 1, n):
            diff = measure([a - b for a, b in zip(series[i], series[j])])
            check(diff <= 6 * sum(deficits[i : j + 1]), "local moving-cell inequality")
            # Integrate each cross moment by polarization of exact square integrals.
            d = [a - b for a, b in zip(series[i], series[j])]
            for k in {0, i, j, n}:
                cross = (
                    measure([a + b for a, b in zip(d, series[k])])
                    - diff
                    - measure(series[k])
                ) / 2
                check(
                    abs(cross)
                    <= (deficits[i] + deficits[j]) / 2 + 3 * sum(deficits[i : j + 1]),
                    "local cross moment",
                )
    energy = F(0)
    sequences = Q
    for m in range(13):
        energy += F(2, (m + 1) ** 2 * comb(2 * m + 2, m + 1)) * sum(
            square(v) for v in zip(*sequences)
        )
        sequences = [[v[(j + 1) % n] - v[j] for j in range(n)] for v in sequences]
    check(energy <= n, "aliased Parseval energy")
    return z, cell


def tail_test(values):
    m = len(values)
    dx = F(2, m)
    for k in range(m + 1):
        a, b = values[: m - k], values[k:]
        L, R = dx * sum(a), dx * sum(b)
        pair = dx * sum(x * (1 - y) + y * (1 - x) for x, y in zip(a, b))
        length = (m - k) * dx
        check(
            pair <= min(L + R, 2 * length - L - R, length),
            "paired physical tail and profile marginals",
        )


def harmonic_examples(cell, n):
    import math

    q = [
        F(round(-math.cos(2 * math.pi * i / n) * 10**10 / n), 10**10)
        for i in range(n + 1)
    ]
    check(q == q[::-1], "even harmonic weights")
    X = [sum(a * b for a, b in zip(q, w)) for w in cell]
    mean = sum(a + b for a, b in zip(X, X[1:])) / (2 * (len(X) - 1))
    e2 = sum(a * a + a * b + b * b for a, b in zip(X, X[1:])) / (3 * (len(X) - 1))
    tv = sum(abs(a - b) for a, b in zip(q, q[1:]))
    check(e2 - mean**2 <= tv**2 / 12, "Neumann-free harmonic variance")
    check(all(abs(x - mean) <= tv / 2 for x in X), "harmonic range around mean")
    for z in cell:
        for i, j in [(1, n - 1), (2, n - 2)]:
            for a in (-1, 1):
                for b in (-1, 1):
                    check((1 + a * z[i]) * (1 + b * z[j]) >= 0, "cell RLT")
        if n >= 7:
            b = (2, 1, 1, -1, -1, -1)
            lower = F(sum(b) % 2 - sum(x * x for x in b), 2)
            val = sum(
                b[i] * b[j] * z[i + 1] * z[j + 1]
                for i in range(len(b))
                for j in range(i)
            )
            check(val >= lower, "weighted hypermetric")


def subcell_examples(cell, n):
    import itertools
    from r2_subcell import facets

    for shape, m in [
        ((0, 1), 2),
        ((0, 1), 4),
        ((0, 1), 6),
        ((0, 1, 2), 2),
        ((0, 1, 2), 3),
        ((0, 1, 3), 2),
        ((0, 1, 4), 2),
    ]:
        pairs = list(itertools.combinations_with_replacement(shape, 2))
        for start in range(1, n - max(shape)):
            entries = []
            for p, q in pairs:
                i, j = start + p, start + q
                entries.append(
                    sum(
                        (2 * a[i] * a[j] + a[i] * b[j] + b[i] * a[j] + 2 * b[i] * b[j])
                        / 6
                        for a, b in zip(cell, cell[1:])
                    )
                    / (len(cell) - 1)
                )
            from math import lcm

            den = lcm(*(x.denominator for x in entries))
            vec = [int(z * den) for z in entries]
            for weights, cost in facets(shape, m):
                check(
                    m**3 * sum(v * b for v, b in zip(vec, weights)) <= cost * den,
                    "enumerated subcell inequality",
                )


def refined_profiles(values):
    from r2_refine import hat

    fine = 24
    S, _ = smoothed(values, fine)
    fine_even = [(S[fine + j] + S[fine - j]) / 2 for j in range(fine + 1)]
    for m in (2, 3, 4, 6):
        n = fine // m
        c, _ = smoothed(values, n)
        for j in range(n):
            coarse = (c[n + j] + c[n - j]) / 2
            computed = sum(v * fine_even[i] for i, v in hat(j * m, m).items())
            check(computed == coarse, "exact refinement")
            if j:
                check(coarse <= m * fine_even[j], "dilation on a real profile")


def real_profiles():
    from r2_verify import HERE, load
    from r2_witness_profiles import cases, test

    row = load(HERE / "r2_certificate.json.gz")["inner"]
    tags = cases(row)
    count = 0
    for i, values in enumerate(profiles()):
        test(values, row, tags)
        refined_profiles(values)
        tail_test(values)
        n = (5, 7, 9)[i % 3]
        S, cap = smoothed(values, n)
        D = [S[n + j] + S[n - j] for j in range(n + 1)]
        for j in range(1, n + 1):
            check(D[j] <= 6 * j * S[n], "small-lag bound")
            check(S[n + j] <= cap and S[n - j] <= cap, "cap")
            for k in range(1, n + 1 - j):
                check(D[j + k] <= D[j] + D[k], "smoothed triangle")
        for a in (F(1, 8), F(1, 2), F(1), F(2), F(4), F(16)):
            check(
                D[1] / 2 - a * S[n] <= cap * (1 + a) / (1 + 2 * a),
                "overlap of adjacent averaging tents",
            )
        z, cell = offset(values, n)
        from r2_odd import ramp
        from itertools import pairwise

        for j in range(n // 2):
            for k in range(1, n // 2 - j + 1):
                q = ramp(n, j, k)
                Y = [sum(a * b for a, b in zip(q, v)) for v in cell]
                EY = sum(a + b for a, b in pairwise(Y)) / (2 * (len(Y) - 1))
                EY2 = sum(a * a + a * b + b * b for a, b in pairwise(Y)) / (
                    3 * (len(Y) - 1)
                )
                check(EY2 - EY**2 <= F(1, 3), "odd ramp variance")
                # A(x) comes directly from integrals of the left and right density.
                N = len(values)
                dx = F(2, N)
                den = [a - b for a, b in zip(values, values[::-1])]

                def A(x):
                    t = x / dx
                    i = t // 1
                    return dx * (sum(den[:i]) + (t - i) * den[i]) / 2

                lo, hi = F(2 * j, n), F(2 * (j + k), n)
                nodes = sorted(
                    {lo, hi} | {p * dx for p in range(N + 1) if lo < p * dx < hi}
                )
                area = sum((b - a) * (A(a) + A(b)) / 2 for a, b in pairwise(nodes))
                check(EY == n * n * area / k, "exact mean to signed-overlap integral")
        harmonic_examples(cell, n)
        subcell_examples(cell, n)
        for j in range(1, n):
            L = [
                (sum(v[:j]) + v[j] / 2 - sum(v[n - j + 1 :]) - v[n - j] / 2) / (2 * n)
                for v in cell
            ]
            L2 = sum((a * a + a * b + b * b) / 3 for a, b in zip(L, L[1:])) / (
                len(L) - 1
            )
            E = (S[n + j] + S[n - j]) / 2
            eps = F(5, 6 * n)
            check(
                L2 <= (cap / 2 + 2 * eps) * (cap - E) + eps**2,
                "squared signed lag deficit",
            )
        check(2 * S[n] <= z <= 2 * S[n] + F(2, 3 * n), "boundary correction")
        if values == haugland():
            print("Haugland exact peak", cap, flush=True)
        count += 1
    print(
        "PASS", len(tags), "distinct winning lag rows on every real profile", flush=True
    )
    print(
        "PASS",
        count,
        "balanced feasible profiles, all admissible lag pairs at each grid; variance and secants",
        flush=True,
    )


def negative_controls():
    import copy
    from r2_verify import HERE, SPIN_FLOOR, load
    from r2_algebra import prove_int_pd
    from r2_scalar import prepare
    from r2_refine import flow
    from r2_rebase import capture, source

    def reject(operation):
        try:
            operation()
        except ValueError:
            return
        raise RuntimeError("invalid witness accepted")

    cert = load(HERE / "r2_certificate.json.gz")
    src, v4 = source()
    leaf, rec, _, _ = capture(src, v4, 0)
    pi = v4.v3.compute_certified_pi_bounds()

    def proof(row, t):
        margins = prepare(leaf, rec["cert_exact_fr"], pi, row, SPIN_FLOOR)(t)
        check(min(margins) > 0, "inflated threshold")

    target = F(cert["target"])
    row = cert["inner"]
    proof(row, target)
    reject(lambda: proof(row, target + F(1, 10**15)))
    reject(lambda: proof(row, F(".380650")))
    bad = copy.deepcopy(row)
    bad["pieces"][0]["lo"] = "1/100000"
    reject(lambda: proof(bad, target))
    bad = copy.deepcopy(row)
    bad["pieces"][0]["flows"].append([["triangle", 1, 1], "-1/100"])
    reject(lambda: proof(bad, target))
    reject(lambda: flow(["triangle", 0, 1], 100))
    reject(lambda: flow(["dilate", 1, 1, 1], 100))
    reject(lambda: prove_int_pd([[1, 2], [2, 1]], 1))
    print(
        "PASS 7 negative controls: inflated bounds, missing coverage, invalid cuts and non-PD matrix",
        flush=True,
    )


if __name__ == "__main__":
    start = monotonic()
    real_profiles()
    negative_controls()
    from r2_profile500 import diagnostic

    s, q, var = diagnostic()
    print("PASS Haugland n=500, exact S0", s, "exact q", q, "exact Var H", var)
    print("elapsed", round(monotonic() - start, 3), flush=True)
