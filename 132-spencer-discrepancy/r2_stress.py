"""Deterministic exact-arithmetic falsification tests for the R2 proof."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial
from random import Random

import r2_cert as c

rng = Random(13202)
check = c.check


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def had(n):
    return [[1 - 2 * ((i & j).bit_count() % 2) for j in range(n)] for i in range(n)]


def hamming():
    sets = [
        (),
        (4, 5, 6, 7),
        (3, 5, 6),
        (3, 4, 7),
        (2, 5, 7),
        (2, 4, 6),
        (2, 3, 6, 7),
        (2, 3, 4, 5),
    ]
    return [[1 - 2 * (i in row) for i in range(1, 8)] + [0] for row in sets]


def matrix(n, kind):
    if kind == 0:
        return had(n)
    if kind == 1:
        return [r[:n] for r in hamming()[:n]]
    if kind == 2:
        return [
            [
                Q(rng.randrange(-4, 5), 4) if (i < n // 2) == (j < n // 2) else 0
                for j in range(n)
            ]
            for i in range(n)
        ]
    if kind == 3:
        return [[int(i == j) for j in range(n)] for i in range(n)]
    if kind == 4:
        r = [rng.choice([-1, 1]) for _ in range(n)]
        return [[(1 - 2 * (i % 2)) * a for a in r] for i in range(n)]
    if kind == 5:
        return [[rng.choice([-1, 1]) for _ in range(n)] for _ in range(n)]
    return [[Q(rng.randrange(-8, 9), 8) for _ in range(n)] for _ in range(n)]


def null_basis(rows, n):
    a = [[Q(v) for v in r] for r in rows]
    piv = []
    for j in range(n):
        k = next((k for k in range(len(piv), len(a)) if a[k][j]), None)
        if k is None:
            continue
        i = len(piv)
        a[i], a[k] = a[k], a[i]
        a[i] = [v / a[i][j] for v in a[i]]
        for k, r in enumerate(a):
            if k != i:
                a[k] = [v - r[j] * w for v, w in zip(r, a[i])]
        piv.append(j)
    out = []
    for j in range(n):
        if j in piv:
            continue
        v = [Q(0)] * n
        v[j] = Q(1)
        for i, k in enumerate(piv):
            v[k] = -a[i][j]
        out.append(v)
    return out


def pd(mat):
    a = [list(r) for r in mat]
    for i in range(len(a)):
        if a[i][i] <= 0:
            return False
        for j in range(i + 1, len(a)):
            t = a[j][i] / a[i][i]
            for k in range(i + 1, len(a)):
                a[j][k] -= t * a[i][k]
    return True


def heat_jet(h, y, v, order):
    value = Q(0)
    for j, a in h.coefficients.items():
        for i in range(j + 1):
            power = 2 * (j - i)
            if power < order:
                continue
            val = Q(factorial(2 * j), factorial(power - order) * factorial(i) * 2**i)
            value += a * val * y ** (power - order) * v**i / h.wall ** (2 * j)
    return value


def heat_checks(h):
    trials = 0
    for _ in range(245):
        k = rng.randrange(3, 9)
        A = matrix(k, trials % 7)
        walls = rng.randrange(k - 1)
        radial = [Q(rng.choice([0, 1, -1, 999, -999]), 1000) for _ in range(k)]
        basis = null_basis([radial] + A[:walls], k)
        check(len(basis) >= k - 1 - walls, "dependent walls or radial direction")
        gram = [[dot(r, t) for t in basis] for r in basis]
        var = Q(rng.randrange(0, 5), 20)
        scores = [
            rng.choice([h.wall, -h.wall, Q(0), h.wall - Q(1, 2**20), Q(1, 3)])
            for _ in A
        ]
        weights = [heat_jet(h, y, var, 2) for y in scores]
        check(min(weights) >= 0, "heat convexity")
        rdir = [[dot(r, b) for b in basis] for r in A]
        budget = Q(k, k - 1 - walls) * sum(weights)
        diff = [
            [
                sum(w * u[i] * u[j] for w, u in zip(weights, rdir))
                - budget * gram[i][j]
                for j in range(len(basis))
            ]
            for i in range(len(basis))
        ]
        check(not pd(diff), "heat drift on active-wall hyperplanes")
        y = scores[0]
        # Independent exact check of 2 dt Q_t == Q_t'' via polynomial interpolation.
        if trials % 17 == 0:
            deg = max(h.coefficients)
            vals = [heat_jet(h, y, var + i, 0) for i in range(deg + 1)]
            derivative = Q(0)
            for i in range(1, deg + 1):
                vals = [b - a for a, b in zip(vals, vals[1:])]
                derivative += (-1) ** (i - 1) * vals[0] / i
            check(2 * derivative == weights[0], "caloric identity")
        trials += 1
    return trials


def mass_at(P, s):
    if s < P.s:
        return P.end * (P.s / s) ** 2, 2 * P.end * P.s**2 / s**3
    from bisect import bisect_right

    i = bisect_right(P.neg_slopes, -s) - 1
    check(i >= 0, "stress KKT log cutoff")
    z, _, v, g, _ = P.pieces[i]
    return z + (v - s) / g, 1 / g


def pair_checks(P):
    for k in range(360):
        n = 2 + k % 7
        center = Q(17, 10) if k % 4 else Q(13, 10)
        values = [Q(rng.randrange(-110, 111), 100) for _ in range(n)]
        if k % 4 == 0:
            values[0] = center - Q(1, 2 ** (5 + k % 36))
        # All inverse pairs share exactly the same sum of slopes.
        W = []
        gap = []
        mass = 0
        for y in values:
            zp, wp = mass_at(P, center - y)
            zm, wm = mass_at(P, center + y)
            W.append(wp + wm)
            gap.append(wp - wm)
            mass += zp + zm
            rho = Q(rng.randrange(1, 41), 11)
            check(min(wp + wm, rho) <= min(wp, rho) + min(wm, rho), "cap after pairing")
        v = [Q(rng.randrange(-6, 7), 7) for _ in values]
        raw = dot(W, [a * a for a in v])
        rank = dot(gap, v) ** 2 / sum(W)
        check(0 <= raw - rank <= raw and mass > 0, "signed rank-one subtraction")
        # Direct minimization in the common multiplier displacement.
        dm = dot(gap, v) / sum(W)
        explicit = sum(
            (w + g) * (a - dm) ** 2 / 2 + (w - g) * (-a - dm) ** 2 / 2
            for w, g, a in zip(W, gap, v)
        )
        check(explicit == raw - rank, "Schur complement at the KKT multiplier")
    # In the actual logarithmic prefix, f'(a*2^-i)=f'(a)+i*log(2)/V.
    # Choose the exponents on a pair to add to J, including fixed i and
    # a partner mass tending to zero. The common multiplier is exact.
    log_two = c.log_bounds(Q(2))[0]
    for J in range(8, 188):
        rho = Q(1 + J % 43, 13)
        theta = (
            Q(0)
            if rho <= P.B
            else Q(1)
            if rho >= P.V
            else (rho - P.B) / (P.Z * rho - P.B)
        )
        for i in (1, 2, J // 2, J - 1):
            zp, zm = P.a / 2**i, P.a / 2 ** (J - i)
            check(zp * zm == P.a**2 / 2**J, "shared logarithmic multiplier")
            charge = (zp + zm) * P.T + (i * zp + (J - i) * zm) * log_two / P.V
            W = P.V * (zp + zm)
            check(
                min(W, rho) <= (1 - theta) * charge + theta * rho * (zp + zm),
                "paired cap at extreme KKT slopes",
            )
    # A nonseparable perspective profile: inverse of its explicit two by two Hessian.
    for i in range(1, 80):
        z = Q(i, 13)
        u = z * Q((i % 15) - 7, 8)
        a = Q(9, 7)
        g = Q(2, 3)
        fzz = g + a * u * u / z**3
        fzu = -a * u / z**2
        fuu = a / z
        check(
            fzz / (fzz * fuu - fzu * fzu) == z / a + (u / z) ** 2 / g,
            "perspective Schur formula",
        )
    return 360


def mean_sign(x, temp):
    t = temp**2
    return x * (15 + t * x * x) * (15 + 6 * t) / ((15 + 6 * t * x * x) * (15 + t))


def rounding_checks(P, params, D, number):
    s0, s1, temp, caps = params
    q = c.backward_clock(s0, s1)
    root, rh = c.sqrt_bounds(q)
    v1, _ = c.sqrt_bounds(s1 - 1)
    for trial in range(number):
        n = 3 + trial % 6
        A = matrix(n, trial % 7)
        if trial % 3 == 0:
            for j in range(n):
                A[-1][j] = A[0][j]
        x = [
            rng.choice([Q(0), Q(1, 5), Q(-2, 3), Q(999, 1000), Q(1), Q(-1)])
            for _ in range(n)
        ]
        while sum(1 - v * v for v in x) > s0:
            j = next(j for j in range(n) if abs(x[j]) < 1)
            x[j] = Q(1)
        u = [mean_sign(v, temp) for v in x]
        probs = [(1 + v) / 2 for v in u]
        signed = A + [[-a for a in r] for r in A]
        # Paired offsets with frequent ties and isolated far-out leaders.
        y = [Q(rng.randrange(-5, 6), 4) if trial % 4 else Q(0) for _ in A]
        if trial % 11 == 0:
            y[0] = Q(50)
        y = y + [-v for v in y]
        group = [Q(0)] * len(signed)
        total = Q(0)
        free = [j for j in range(n) if abs(x[j]) < 1]
        delta0 = [Q(0)] * n
        for bits in product((-1, 1), repeat=len(free)):
            delta = delta0[:]
            prob = Q(1)
            for j, bit in zip(free, bits):
                prob *= probs[j] if bit == 1 else 1 - probs[j]
                delta[j] = bit - x[j]
            inc = [dot(row, delta) for row in signed]
            best = max(range(len(y)), key=lambda i: y[i] + inc[i])
            group[best] += prob
            total += prob * inc[best]
        check(sum(group) == 1, "rounding atoms partition unity")
        penalty = Q(0)
        for p in group:
            if not p:
                continue
            z = q * p
            if z < P.a:
                ratio = max(Q(1), c.compact(P.a / z))
                penalty += p * root * (P.T + 2 / P.V + c.log_bounds(ratio)[0] / P.V)
            else:
                penalty += P.f_lower(z) / rh
        check(
            total - penalty + P.V / v1 < D,
            "whole terminal method on an adversarial matrix",
        )
    return number


def clock_checks(s0, s1):
    for j in range(161):
        s = s0 + (s1 - s0) * j / 160
        q = c.backward_clock(s, s1)
        check(0 < q <= s - 1, "clock fits the tangent dimension")
        if s > s0:
            m = -(-s // 1)
            delta = min(Q(1, 10000), s - (m - 1), (s - s0) / 2)
            below = c.backward_clock(s - delta, s1)
            check(
                q - below == Q(m, m - 1) * delta,
                "left derivative including integer joins",
            )
    return 161


def brute(K):
    for j in range(350):
        n = 2 + j % 7
        A = matrix(n, j % 7)
        common = 120
        integer = [[int(v * common) for v in row] for row in A]
        best = min(
            max(abs(dot(r, x)) for r in integer) for x in product((-1, 1), repeat=n)
        )
        check(best**2 <= n * (common * K) ** 2, "enumerated matrix")
    h = Counter(
        max(abs(dot(r, x)) for r in hamming()) for x in product((-1, 1), repeat=8)
    )
    check(h == {5: 224, 7: 32}, "sharp Hamming lower example")
    return 350


def weights(P, z):
    from bisect import bisect_right

    if z < P.a:
        ll, hh = c.log_bounds(P.a / z)
        return P.V * z, z * (P.T + ll / P.V), z * (P.T + hh / P.V)
    if z > P.end:
        return 2 * z * c.sqrt_bounds(z / P.end)[1] / P.s, P.B, P.B
    f, p = P.quadratic(z)
    b = 2 * z * p - f
    i = bisect_right(P.knots, z) - 1
    w = 1 / P.pieces[i][3]
    if z == P.knots[i]:
        w = max(w, 1 / P.pieces[i - 1][3] if i else P.a * P.V)
    if z == P.end:
        w = max(w, 2 * z / P.s)
    return w, b, b


def face_trials(P):
    for j in range(210):
        k = 3 + j % 6
        rows = matrix(k, j % 7)
        radial = [Q(rng.randrange(-3, 4), 5) for _ in range(k)]
        basis = null_basis([radial if any(radial) else [1] + [0] * (k - 1)], k)
        gram = [[dot(r, t) for t in basis] for r in basis]
        d = Q(k - 1) - Q(j % 3, 5)
        raw = [rng.randrange(1, 11) for _ in range(2 * k)]
        if j % 3:
            raw[j % len(raw)] = 2 ** (j % 40 + 1)
        if j % 7 == 0:
            raw = [1] * (2 * k)
        zz = [d * r / sum(raw) for r in raw]
        vals = [weights(P, z) for z in zz]
        W = [vals[i][0] + vals[i + k][0] for i in range(k)]
        b = sum(v[2] for v in vals)
        rr = [[dot(r, v) for v in basis] for r in rows]
        cap = min(k * P.V, Q(k, k - 1) * b, b + P.V) + Q(1, 10**11)
        diff = [
            [
                sum(w * r[i] * r[column] for w, r in zip(W, rr)) - cap * gram[i][column]
                for column in range(k - 1)
            ]
            for i in range(k - 1)
        ]
        check(not pd(diff), "combined rows in the fractional face")
    return 210


def main():
    for P, H, params, D in [
        (c.leading(), c.EARLY, c.ROUND_A, c.D_A),
        (c.finite(), c.MID, c.ROUND_B, c.D_B),
    ]:
        print(
            "heat faces",
            heat_checks(H),
            "KKT trials",
            pair_checks(P),
            "capped frames",
            face_trials(P),
            "clock probes",
            clock_checks(*params[:2]),
            "complete rounding trials",
            rounding_checks(P, params, D, 160),
            flush=True,
        )
    print("exhaustive signing checks", brute(c.Q("2.833770982077")))
    print("PASS")


if __name__ == "__main__":
    main()
