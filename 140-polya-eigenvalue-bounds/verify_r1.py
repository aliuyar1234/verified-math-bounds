#!/usr/bin/env python3
"""Track 140. Rational certificates and reproducible Dirichlet spectrum tests.

NumPy/SciPy propose witnesses and supply numerical domain spectra. Certificate
acceptance uses only Python integers and fractions. Run with python3 -B.
"""

from fractions import Fraction as Q
from math import ceil, comb, floor, gamma, pi, sqrt
from heapq import heappop, heappush
import argparse

import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.special import jn_zeros, jv, yv

# (a,u,b,g,d). h=2/n-b. All declared numerical trials are exact rationals.
JOINT = {
    2: ("2.188", ".18598", ".42509", ".04572", ".01055"),
    3: ("1.74464", ".11821", ".29573", ".03497", ".01671"),
    4: ("1.54137", ".08224", ".22538", ".02762", ".02172"),
    5: ("1.42484", ".05777", ".18234", ".02191", ".02665"),
    6: ("1.348", ".035", ".154", ".017", ".035"),
    7: ("1.298", ".0145", ".135", ".0036", ".030"),
    8: ("1.258", ".0147", ".115", ".0025", ".0245"),
    9: ("1.229", ".0064", ".102", ".0021", ".0316"),
    10: ("1.2054", ".0064", ".0907", ".0071", ".0367"),
}
NOV_TRIAL = [
    "2.223321",
    "1.769572",
    "1.559532",
    "1.438974",
    "1.360913",
    "1.306303",
    "1.265981",
    "1.235002",
    "1.210462",
]
SCALE = 10**12


def rational_guess(x):
    return Q(round(x * SCALE), SCALE)


def round_up(x, scale=SCALE):
    return Q(ceil(x * scale), scale)


def outward_root(q, n, digits=9):
    """Integer grid enclosure for q**(1/n)."""
    unit = 10**digits
    low, high = 0, unit
    while high**n * q.denominator < unit**n * q.numerator:
        high *= 2
    while low + 1 < high:
        m = (low + high) // 2
        if m**n * q.denominator <= unit**n * q.numerator:
            low = m
        else:
            high = m
    return Q(low, unit), Q(high, unit)


def format_fixed(q, digits):
    scaled = q * 10**digits
    assert scaled.denominator == 1
    val = scaled.numerator
    return f"{val // 10**digits}.{val % 10**digits:0{digits}d}"


def wx_september(n):
    if n == 2:
        # x-log(x)=3/2. Enclose log by its atanh series and a geometric tail.
        def sign(y):
            z = (y - 1) / (y + 1)
            term, total = z, Q(0)
            for i in range(56):
                total += 2 * term / (2 * i + 1)
                term *= z * z
            rem = 2 * term / (113 * (1 - z * z))
            val = y - Q(3, 2) - total
            assert val > rem or val < 0
            return val > 0
    else:

        def sign(y):
            return (n - 2) * y**n - n * y ** (n - 2) + Q(8, n + 2) > 0

    lo, hi = Q(1), Q(4)
    for _ in range(48):
        m = (lo + hi) / 2
        if sign(m):
            hi = m
        else:
            lo = m

    def coeff(y):
        if n == 2:
            return 1 / (y - Q(1, 2))
        return Q(n - 2) ** 2 / (n * y ** (n - 2) - 2) ** 2

    if n == 2:
        return coeff(hi), coeff(lo)
    return outward_root(coeff(hi), n)[0], outward_root(coeff(lo), n)[1]


def witnesses(r, a, u, b, h, kinetic=None):
    """Floating proposals only. Reliability and optimality are unnecessary."""
    kinetic = 1 - u if kinetic is None else kinetic
    A0 = a - kinetic * r * r
    if r < 1:
        q = a - (kinetic + u + b + h) * r * r
        if q > 0:
            y = r * (h + 2 * b + 2 * u) / (2 * q)
            if q * y * y <= u:
                return y, q, r, r * r, True
    bsum = b + u
    disc = h * h * r * r + 4 * bsum * A0
    if bsum <= 0:
        left, right = -1.0, 1.0
    elif disc <= 0:
        return 0.0, 1.0, 0.0, 1.0, False
    else:
        left = max(-1.0, (-h * r - sqrt(disc)) / (2 * bsum))
        right = min(1.0, (-h * r + sqrt(disc)) / (2 * bsum))
    if left >= right:
        return 0.0, 1.0, 0.0, 1.0, False

    def state(p):
        c = (r - p) ** 2
        A = max(0.0, A0 - bsum * p * p - h * r * p)
        if c == 0:
            v = 0.0 if u > 0 else 1 - p * p
        elif u > 0:
            v = min(1 - p * p, A / (u * (sqrt(1 + A / (u * c)) + 1)))
        else:
            v = 1 - p * p
        f = v / (v + c) if v + c else 1.0
        F = A - u * v
        return f * F, v, f, F

    p = minimize_scalar(
        lambda z: -state(z)[0],
        bounds=(left, right),
        method="bounded",
        options={"xatol": 1e-13},
    ).x
    _, v, f, F = state(p)
    if f <= 0 or F <= 0 or v + (r - p) ** 2 == 0:
        return 0.0, 1.0, 0.0, 1.0, False
    return (r - p) / (v + (r - p) ** 2), F / f, p, p * p + v, False


def joint_witness(r, A, U, b, h, K, delta):
    if not delta:
        return witnesses(r, A, U, b, h, K)
    # Any proposed tangent yields a correct upper bound. Find a useful contact.
    lo, hi = 0.0, 1.0
    for _ in range(17):
        anchor = (lo + hi) / 2
        ans = witnesses(r, A + delta * anchor**2, U + 2 * delta * anchor, b, h, K)
        if ans[3] > anchor:
            lo = anchor
        else:
            hi = anchor
    return ans


def polynomial_integral(n, left, right, poly):
    return sum(
        c * Q(n, n + i) * (right ** (n + i) - left ** (n + i))
        for i, c in enumerate(poly)
    )


def certify(n, params, cells, need_lower=False):
    """Integrate rational upper supports; optional rigorous lower Riemann sum."""
    a, u, b = params[:3]
    g = params[3] if len(params) >= 4 else Q(0)
    delta = params[4] if len(params) >= 5 else Q(0)
    K, A = 1 - u, a - g
    U0, U2 = u - g * (2 + Q(4, n)), g * (1 + Q(4, n)) - delta
    h = Q(2, n) - b
    # U2*t*E >= min(0,U2)*t. A positive U0*E is at least U0*p^2.
    decay = K + min(0, U2) - h * h / (4 * (b + max(0, U0)))
    capA = A - min(0, U0)
    assert a > 1 and K > 0 and b > 0 and g >= 0 and delta >= 0 and decay > 0
    maxr = outward_root(capA / decay, 2, 7)[1]
    af, kf, bf, hf = map(float, (A, K, b, h))

    def enclose_cell(l, r, depth):
        mass = r**n - l**n
        # F <= a-decay*s^2, S <= 1 on this entire cell.
        Ulo = U0 + min(U2 * l * l, U2 * r * r)
        local_decay = K - h * h / (4 * (b + max(0, Ulo)))
        coarse = (
            max(Q(0), A - min(0, Ulo) - min(local_decay * l * l, local_decay * r * r))
            * mass
        )
        if delta and coarse and l * l > 1:
            # Tangents to -delta*E^2 sharpen the support cutoff independently
            # of the pointwise witness, including cells beyond the support.
            for e in (Q(0), Q(1, 8), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)):
                ue = Ulo + 2 * delta * e
                dk = K - h * h / (4 * (b + max(0, ue)))
                bound = A + delta * e * e - min(0, ue) - min(dk * l * l, dk * r * r)
                coarse = min(coarse, max(0, bound) * mass)
                if ue > 0 and l > 1:
                    # For v=E-p^2, F<=bound-ue*v and S<=v/(l-1)^2.
                    coarse = min(
                        coarse, max(0, bound) ** 2 * mass / (4 * ue * (l - 1) ** 2)
                    )
        if not coarse:
            return Q(0), Q(0)
        mid = (l + r) / 2
        Um = U0 + U2 * mid * mid
        y0, q0, p0, e0, cusp = joint_witness(
            float(mid), af, float(Um), bf, hf, kf, float(delta)
        )
        y, q = rational_guess(y0), max(Q(1, SCALE), rational_guess(q0))
        anchor = max(Q(0), min(Q(1), rational_guess(e0)))
        c = q * y * y - ((Um if delta else Ulo) + 2 * delta * anchor)
        B = b - min(0, c)
        v0, v1 = 2 * q * y, -(h + 2 * q * y * y)
        # Maximize F + q*S over E in [p^2,1], then over all real p.
        d0 = A + delta * anchor * anchor + q + max(0, c) + v0 * v0 / (4 * B)
        d1 = -2 * q * y + v0 * v1 / (2 * B)
        d2 = q * y * y - K + v1 * v1 / (4 * B)
        den = [d0, d1, d2]
        if delta and U2:
            # -delta*(E-anchor)^2 - (U(s)-Um)*(E-anchor)
            # <= (U(s)-Um)^2/(4*delta), uniformly in E.
            z = U2**2 / (4 * delta)
            den = [
                d0 + anchor * U2 * mid**2 + z * mid**4,
                d1,
                d2 - anchor * U2 - 2 * z * mid**2,
                0,
                z,
            ]
        poly = [
            sum(
                den[i] * den[j - i]
                for i in range(max(0, j - len(den) + 1), min(len(den), j + 1))
            )
            for j in range(2 * len(den) - 1)
        ]
        major = polynomial_integral(n, l, r, poly) / (4 * q)
        assert major >= 0
        # Keeping a common outward-rounded denominator prevents denominator growth.
        upper_cell = min(coarse, major)
        lower_cell = Q(0)
        if need_lower:
            # Positive trial value throughout the cell (no optimizer assumption).
            if cusp and r <= 1:
                minor = polynomial_integral(
                    n, l, r, (A, 0, -(K + U0 + b + h), 0, -U2 - delta)
                )
            else:
                p = max(-1, min(1, rational_guess(p0)))
                E = max(p * p, min(1, rational_guess(e0)))
                v = E - p * p
                denom = v + (mid - p) ** 2
                minor = Q(0)
                if denom and max(v + (l - p) ** 2, v + (r - p) ** 2) <= 2 * denom:
                    # Tangent lower bound for 1/D. Nonnegative throughout this cell.
                    S = [
                        v * (2 * denom - v - p * p) / denom**2,
                        2 * v * p / denom**2,
                        -v / denom**2,
                    ]
                    F = [A - U0 * E - delta * E * E - b * p * p, -h * p, -K - U2 * E]
                    coeff = [
                        sum(
                            S[i] * F[j - i] for i in range(max(0, j - 2), min(2, j) + 1)
                        )
                        for j in range(5)
                    ]
                    minor = polynomial_integral(n, l, r, coeff)
            lower_cell = max(0, minor)
            assert lower_cell <= upper_cell
            if delta and depth < 5 and upper_cell - lower_cell > Q(1, 10**8):
                lo1, hi1 = enclose_cell(l, mid, depth + 1)
                lo2, hi2 = enclose_cell(mid, r, depth + 1)
                lower_cell = max(lower_cell, lo1 + lo2)
                upper_cell = min(upper_cell, hi1 + hi2)
        return Q(floor(lower_cell * 10**18), 10**18), round_up(upper_cell, 10**18)

    lower = upper = Q(0)
    for j in range(cells):
        lo, hi = enclose_cell(maxr * j / cells, maxr * (j + 1) / cells, 0)
        lower += lo
        upper += hi
    cert = outward_root(((a - 1) / upper) ** 2, n)[0]
    other = outward_root(((a - 1) / lower) ** 2, n)[1] if need_lower else None
    return cert, other


def box_modes(lengths, count):
    """Priority enumeration of the sorted positive lattice orthant."""
    n = len(lengths)
    weights = (pi / np.array(lengths)) ** 2

    def energy(index):
        return sum(w * j * j for w, j in zip(weights, index))

    first = (1,) * n
    heap, seen, out = [(energy(first), first)], {first}, []
    while len(out) < count:
        en, idx = heappop(heap)
        out.append((en, idx))
        for axis in range(n):
            new = idx[:axis] + (idx[axis] + 1,) + idx[axis + 1 :]
            if new not in seen:
                seen.add(new)
                heappush(heap, (energy(new), new))
    return out


def ball_modes(n, cutoff):
    """Bessel separation with a frequency cutoff, including angular multiplicities."""
    out = []
    for ell in range(ceil(cutoff) + 1):
        nu = ell + (n - 2) / 2
        if n % 2 == 0:
            roots = jn_zeros(int(nu), ceil(cutoff / pi) + 2)
        else:
            grid = np.arange(max(0.1, nu), cutoff + 0.251, 0.25)
            vals = jv(nu, grid)
            roots = [
                brentq(lambda z: jv(nu, z), x, y)
                for x, y, v, w in zip(grid, grid[1:], vals, vals[1:])
                if v * w < 0
            ]
        mult = comb(ell + n - 1, n - 1) - (comb(ell + n - 3, n - 1) if ell >= 2 else 0)
        for z in roots:
            if z <= cutoff:
                out.extend([z * z] * mult)
    return np.sort(out)


def annulus_modes(inner, cutoff):
    out = []
    # Angular potential is >= m^2. The following is a numerical root search.
    for m in range(ceil(cutoff) + 1):

        def det(z):
            return jv(m, z) * yv(m, inner * z) - yv(m, z) * jv(m, inner * z)

        grid = np.linspace(max(0.5, m), cutoff, ceil(cutoff * 6) + 1)
        vals = det(grid)
        for x, y, v, w in zip(grid, grid[1:], vals, vals[1:]):
            if v * w < 0:
                root = brentq(det, x, y)
                out.extend([root * root] * (1 if m == 0 else 2))
    return np.sort(out)


def box_current_checks(rng):
    # Independent quadrature-free calculation of P(-i d/dx)P and the plane-wave Gram.
    lengths = (1.0, 1.37)
    modes = box_modes(lengths, 30)
    spec = np.array([v for v, _ in modes])
    idx = np.array([j for _, j in modes])
    lam = spec / spec[-1]
    mats = []
    for axis, length in enumerate(lengths):
        m, j = idx[:, axis, None], idx[None, :, axis]
        den = m * m - j * j
        raw = np.divide(
            4 * m * j, length * den, out=np.zeros_like(den, dtype=float), where=den != 0
        )
        raw *= (m + j) % 2 * (idx[:, 1 - axis, None] == idx[None, :, 1 - axis])
        mats.append(-1j * raw / sqrt(spec[-1]))
    B = sum(A @ A for A in mats)
    I = sum(np.vdot(A, A).real for A in mats)
    assert I <= sum(1 - lam) + 1e-10
    for _ in range(800):
        eta = rng.normal(size=2) * rng.uniform(0.01, 2)
        r = np.linalg.norm(eta)
        xi = eta * sqrt(spec[-1])
        q = np.ones(len(modes), complex)
        for a, L in enumerate(lengths):
            phase = xi[a] * L
            m = idx[:, a]

            def integral(x):
                return np.exp(1j * x / 2) * np.sinc(x / (2 * pi))

            q *= sqrt(2) * (integral(phase + m * pi) - integral(phase - m * pi)) / (2j)
        f = np.vdot(q, q).real
        w = q / sqrt(f)
        E = np.vdot(w, lam * w).real
        current = np.array([np.vdot(w, A @ w).real for A in mats])
        p = eta @ current / r
        assert f * (E + r * r - 2 * r * p) <= E - p * p + 2e-10
        v = sum(np.vdot(A @ w, A @ w).real for A in mats)
        sigma = max(0.0, v - p * p)
        Bw = B @ w
        Aw = (eta[0] * mats[0] + eta[1] * mats[1]) @ w / r
        assert (
            abs(np.vdot(Aw, Bw).real - p**3)
            <= min(3 * sigma, sqrt(sigma) / 2 + sigma) + 1e-10
        )
        assert -1e-10 <= np.vdot(Bw, Bw).real - p**4 <= 6 * sigma + 1e-10
        assert f * np.sum((eta - current) ** 2) <= (1 - f) * (E - v) + 2e-10
    return 800


def stress(constants):
    rng = np.random.default_rng(140)
    summary = {}

    def test(name, n, V, spectrum):
        ls = np.asarray(spectrum, dtype=float)
        k = np.arange(1, len(ls) + 1)
        assert len(ls) and np.all(ls > 0) and np.all(np.diff(ls) >= -1e-9)
        W = (2 * pi) ** 2 * (k / (pi ** (n / 2) / gamma(1 + n / 2) * V)) ** (2 / n)
        ratios = ls / W
        m = np.cumsum(ls) / k
        m2 = np.cumsum(ls * ls) / k
        assert np.min(ratios) >= float(constants[n]) - 1e-8
        assert np.all(1 - (2 + 4 / n) * m / ls + (1 + 4 / n) * m2 / ls**2 <= 1e-9)
        assert np.all(m / W >= n / (n + 2) - 1e-9)
        if n == 2:
            assert np.all((4 * m - ls) * ratios >= 2 * m - 1e-7 * ls)
        old_min, old_count = summary.get(name, (float("inf"), 0))
        summary[name] = min(old_min, min(ratios)), old_count + len(ls)

    for n in range(2, 11):
        for name, lengths in [
            ("cube", [1.0] * n),
            ("thin box", [0.01] + [1.0] * (n - 1)),
            ("unequal box", rng.uniform(0.4, 2.0, n)),
        ]:
            modes = box_modes(lengths, 240)
            test(name, n, np.prod(lengths), [s for s, _ in modes])
        unit = pi ** (n / 2) / gamma(1 + n / 2)
        base = ball_modes(n, 13.0 if n > 5 else 22.0)
        for name, radii in [
            ("ball", [1.0]),
            ("equal balls", [1.0] * 11),
            ("unequal balls", [1.0, 0.72, 1.31, 0.39]),
        ]:
            spectrum = np.sort(np.concatenate([base / r**2 for r in radii]))
            # Every omitted root lies above this common union cutoff.
            spectrum = spectrum[spectrum <= base[-1] / max(radii) ** 2 + 1e-9][:900]
            test(name, n, unit * sum(r**n for r in radii), spectrum)
        for _ in range(14):
            radii = rng.uniform(0.36, 1.7, rng.integers(2, 10))
            vals = np.sort(np.concatenate([base / r**2 for r in radii]))
            vals = vals[vals <= base[-1] / max(radii) ** 2 + 1e-9][:330]
            test("random disjoint balls", n, unit * sum(radii**n), vals)
    for inner, cut in ((0.22, 29), (0.61, 39), (0.92, 70)):
        test("annulus", 2, pi * (1 - inner**2), annulus_modes(inner, cut))
    for name, (low, count) in summary.items():
        print(f"  {name:23s} {count:6d} indices, minimum Weyl ratio {low:.8f}")
    print(f"  {box_current_checks(rng)} projected plane waves passed on a rectangle")


def feasible_density(l, r, p, V):
    """Polynomial lower support for the Gram cap with E=p*p+V."""
    m = (l + r) / 2
    z = rational_guess(float(1 / (V + (m - p) ** 2)))
    denmax = V + max((l - p) ** 2, (r - p) ** 2)
    if z >= 0 and z * denmax <= 2:
        coeff = [
            V * (2 * z - (V + p * p) * z * z),
            2 * V * p * z * z,
            -V * z * z,
        ]
    else:
        coeff = [Q(floor(10**8 * V / denmax), 10**8)]
    return coeff


def november_ceiling(n, a, cells):
    b = Q(2, n)

    def profile(cut):
        end = outward_root(cut, 2, 7)[0]
        M = cost = Q(0)
        for i in range(cells):
            l, r = end * i / cells, end * (i + 1) / cells
            _, _, p0, _, _ = witnesses(
                float((r + l) / 2), float(cut), 0.0, float(b), 0.0
            )
            p = max(Q(-1), min(Q(1), rational_guess(p0)))
            if p * p == 1:
                continue
            coeff = feasible_density(l, r, p, 1 - p * p)
            dm = polynomial_integral(n, l, r, coeff)
            dt = polynomial_integral(n, l, r, [0, 0] + coeff)
            M += dm
            cost += dt + (b * p * p - 1) * dm
        return M, cost

    delta = Q(1, 10000 * n)
    for _ in range(12):
        m1, z1 = profile(a - delta)
        m2, z2 = profile(a + delta)
        if z1 <= 0 <= z2 and z2 > z1:
            mass = (z2 * m1 - z1 * m2) / (z2 - z1)
            return outward_root(1 / mass**2, n)[1]
        delta *= 2
    raise ArithmeticError("Could not bracket the old variational constraint")


def planar_profile(params, cells):
    """Rational feasible local states. Return exact mass and four constraint integrals."""
    n = 2
    a, u, b, g, delta = params
    h = 1 - b
    end = Q(2)
    rows = [Q(0)] * 8  # 1,t,E,p^2,rp,tE,E^2,rp^3-p^4, integrated against f
    for j in range(cells):
        l, r = end * j / cells, end * (j + 1) / cells
        m = (l + r) / 2
        U = u - 4 * g + (3 * g - delta) * m * m
        _, _, p0, E0, cusp = joint_witness(
            float(m),
            float(a - g),
            float(U),
            float(b),
            float(h),
            float(1 - u),
            float(delta),
        )
        if cusp and r <= 1:
            M, T, T2 = (polynomial_integral(n, l, r, [0] * i + [1]) for i in (0, 2, 4))
            vals = (M, T, T, T, T, T2, T2, 0)
        else:
            p = Q(round(10000 * p0), 10000)
            E = max(p * p, min(1, Q(round(10000 * E0), 10000)))
            V = E - p * p
            if V <= 0:
                continue
            # Empty cells past the positive support must carry zero mass.
            if (
                a - g - (1 - u) * m * m - U * E - delta * E * E - b * p * p - h * m * p
                <= 0
            ):
                continue
            coeff = feasible_density(l, r, p, V)
            M, R, T = (polynomial_integral(n, l, r, [0] * i + coeff) for i in range(3))
            vals = (
                M,
                T,
                E * M,
                p * p * M,
                p * R,
                E * T,
                E * E * M,
                p**3 * R - p**4 * M,
            )
        rows = [x + y for x, y in zip(rows, vals)]
    return rows


def rational_solve(mat, vec):
    rows = [list(r) + [v] for r, v in zip(mat, vec)]
    for i in range(len(rows)):
        z = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[z], rows[i] = rows[i], rows[z]
        denom = rows[i][i]
        rows[i] = [x / denom for x in rows[i]]
        for k in range(len(rows)):
            if k != i:
                mult = rows[k][i]
                rows[k] = [x - mult * y for x, y in zip(rows[k], rows[i])]
    return [r[-1] for r in rows]


def round2_witness(cells=480, steps=(".0035", ".0025", ".003", ".0006", ".0006")):
    from scipy.optimize import linprog

    # Distinct local maximizers around the dual trial, mixed in angular sectors.
    base = list(map(Q, JOINT[2]))
    candidates = [base]
    for i, step in enumerate(map(Q, steps)):
        for factor in (-1, 1):
            row = base.copy()
            row[i] += factor * step
            candidates.append(row)
    data = [planar_profile(x, cells) for x in candidates]

    def cons(row):
        M, T, E, P, S, TE, EE, _ = row
        return [E - T, P - S, T + S - M, 3 * TE - 4 * E + M, EE - TE]

    c = [cons(row) for row in data]
    cols = [[Q(1)] + col for col in c]
    M = np.array(cols, dtype=float).T
    lp = linprog(
        [-float(r[0]) for r in data],
        A_eq=M,
        b_eq=[1, 0, 0, 0, 0, 0],
        bounds=(0, None),
        method="highs",
    )
    assert lp.success
    idx = np.flatnonzero(lp.x > 1e-10)
    assert len(idx) == 6
    mat = [[cols[j][i] for j in idx] for i in range(6)]
    weights = rational_solve(mat, [Q(1)] + [Q(0)] * 5)
    assert min(weights) > 0 and sum(weights) == 1
    row = [sum(w * data[j][i] for w, j in zip(weights, idx)) for i in range(8)]
    assert cons(row) == [0] * 5
    mass, T, E, P, S, TE, E2, quartic = row
    assert mass * (4 * E - mass) >= 0 and 4 * E - mass >= 2 * E * mass  # Speciel
    assert -Q(43, 10000) < quartic / mass < -Q(41, 10000)
    return 1 / mass, quartic / mass


def synthetic_checks():
    # Negative controls. An abstract prefix can obey the older scalar inequalities
    # without admitting a Dirichlet spectral projection satisfying the signed moment.
    rng = np.random.default_rng(14007)
    for _ in range(300):
        k = int(rng.integers(12, 180))
        lam = np.sort(rng.uniform(0.986, 1.0, k))
        lam /= lam[-1]
        j = np.arange(1, k + 1)
        mean = np.cumsum(lam) / j
        second = np.cumsum(lam**2) / j
        rho = float(rng.uniform(1.43, 1.46))
        # Weyl scale at prefix j is rho*j/k. Test every prefix, not just the end.
        W = rho * j / k
        assert np.all(1 - 4 * mean / lam + 3 * second / lam**2 <= 1e-10)
        assert np.all(lam / W >= 2 * mean / (4 * mean - lam))
        scaled = W / lam
        # Exact W-X 2D bathtub normalized moment at each mass (numeric diagnostic).
        minmean = np.where(scaled <= 1, scaled / 2, (np.exp(scaled - 1) - 0.5) / scaled)
        assert np.all(mean / lam >= minmean - 1e-12)
        assert 1 / rho < 0.701
    # Separate direct Fourier check of the signed matrix identity on (0,1).
    from scipy.special import roots_legendre

    x, w = roots_legendre(12)
    edges = np.arange(-4096.0, 4097.0, 4.0)
    xi = (edges[:-1, None] + 2 * (1 + x)).ravel()
    weight = np.tile(w * 2 / (2 * pi), len(edges) - 1)
    modes = np.arange(1, 9)

    def integ(x):
        return np.exp(1j * x / 2) * np.sinc(x / (2 * pi))

    F = (
        sqrt(2)
        * (integ(xi[:, None] + modes * pi) - integ(xi[:, None] - modes * pi))
        / (2j)
    )
    measured = (F.T * (xi * weight)) @ F.conj()
    m, j = modes[:, None], modes[None, :]
    ref = np.divide(4.0 * m * j, m * m - j * j, out=np.zeros((8, 8)), where=m != j)
    ref = -1j * ref * ((m + j) % 2)
    assert np.max(np.abs(measured - ref)) < 1e-5
    print(
        "  300 synthetic prefixes passed the older scalar tests and failed the new bound"
    )
    print("  Direct 1D signed Fourier matrix quadrature passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=1200)
    args = parser.parse_args()
    if args.cells < 200:
        parser.error("--cells must be at least 200")
    const = {}
    print(
        "Rational certificates. Endpoints round outward. Nov includes the full supremum."
    )
    print(
        " n    Li-Yau      Sep W-X      Speciel     Nov optimum enclosure       Round 1 fixed-trial enclosure"
    )
    for n in range(2, 11):
        params = list(map(Q, JOINT[n]))
        v, V = certify(n, params, args.cells, True)
        const[n] = v
        old, oldhi = certify(n, [Q(NOV_TRIAL[n - 2]), Q(0), Q(2, n)], args.cells, True)
        oldhi = november_ceiling(n, Q(NOV_TRIAL[n - 2]), args.cells)
        sep, sep_hi = wx_september(n)
        assert v > oldhi and v > sep_hi
        sep_rounded = Q(floor(sep * 10**6 + Q(1, 2)), 10**6)
        assert sep_rounded == Q(floor(sep_hi * 10**6 + Q(1, 2)), 10**6)
        if n == 2:
            assert v > Q(2, 3)

        def bracket(low, high):
            x = Q(floor(low * 10**6), 10**6)
            y = Q(ceil(high * 10**6), 10**6)
            return f"[{format_fixed(x, 6)}, {format_fixed(y, 6)}]"

        print(
            f"{n:2d} {n:2d}/{n + 2:<3d}      {format_fixed(sep_rounded, 6)}      {'2/3' if n == 2 else ' - ':3s}       "
            f"{bracket(old, oldhi)}      {bracket(v, V)}"
        )
    wall, variance = round2_witness()
    print(
        "Planar relaxation upper obstruction <=", format_fixed(round_up(wall, 10**9), 9)
    )
    print("  Angular mixture has exact zero residual in all five moment constraints.")
    print("  Quartic signed-current residual (normalized):", float(variance))
    stress(const)
    synthetic_checks()


if __name__ == "__main__":
    main()
