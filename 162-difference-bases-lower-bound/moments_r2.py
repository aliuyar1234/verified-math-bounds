"""Exact controls for short-lag comparison and doubled-circle moment tests."""

from fractions import Fraction as F
from math import factorial
from verify_r1 import TH, TH_HI, DEN, up, down, sqrt_up, sinc_upper, require
from verify_r1 import sinc_at_mode


def sinc_box(lo, hi):
    raw = sinc_upper(lo)
    err = 2 * lo**160 / factorial(161) + F(1, DEN)
    return down(raw - err - (hi - lo) / 2), up(raw + (hi - lo) / 2)


def sqrt_box(lo, hi):
    return max(0, sqrt_up(max(0, lo)) - F(2, DEN)), sqrt_up(max(0, hi))


def split_atom_check():
    c = F("2.434654377")
    w = F(".398")
    a = F(".4")
    _, sf = sinc_box(5 * TH * w / 2, 5 * TH_HI * w / 2)
    gap = down(2 * w * (1 - sf) / c - (1 - a) ** 2)
    deficit = up(1 - 2 * (1 - sinc_at_mode(1)) / c)
    ratio = up(F(25, 4) * deficit / gap)
    require(gap > 0 and ratio < F(".013"), "balanced antipodal atoms")
    print(
        "Two antipodal atoms of combined mass >= 0.4 have smaller/larger ratio <=",
        ratio,
    )
    return ratio


def finite_moments():
    # Phases in units of 10^-8 radians. The first coefficient is positive
    # after rotation and the second is exactly zero at the Leech endpoint.
    phases = [
        0,
        0,
        0,
        -325430985,
        -357603622,
        -474945630,
        -568418438,
        -635088692,
        -750385530,
        -834293040,
        -913688626,
    ]
    s0, s1 = sinc_box(TH, TH_HI)
    clo, chi = 2 * (1 - s1), 2 * (1 - s0)
    centers = [(F(1), F(0))]
    radius = F(0)
    for k in range(1, len(phases)):
        if k == 2:
            centers.append((F(0), F(0)))
            continue
        low, high = sinc_box(k * TH / 2, k * TH_HI / 2)
        a, b = sqrt_box(1 - 2 * (1 - low) / clo, 1 - 2 * (1 - high) / chi)
        t = F(phases[k], 10**8)
        cosine = sum((-1) ** j * t ** (2 * j) / factorial(2 * j) for j in range(40))
        sine = sum(
            (-1) ** j * t ** (2 * j + 1) / factorial(2 * j + 1) for j in range(40)
        )
        er = abs(t) ** 80 / factorial(80)
        require(er < F(1, 10**18) and b <= 1, "phase Taylor error")
        centers.append((down(a * cosine), down(a * sine)))
        radius = max(radius, up(b - a + 2 * er + F(2, DEN)))
    # Real block embedding for the complex Hermitian Toeplitz matrix.
    # A row sum bounds its spectral perturbation. Prove positive
    # definiteness of the rational centers after subtracting that error.
    n = len(centers)
    dim = 2 * n
    shift = 2 * n * radius + F(1, 10**7)
    mat = []
    for i in range(dim):
        row = []
        for j in range(dim):
            s = i % n - j % n
            x, y = centers[abs(s)]
            if s < 0:
                y = -y
            value = x if (i < n) == (j < n) else -y if i < n else y
            row.append(value - (shift if i == j else 0))
        mat.append(row)
    for j in range(dim):
        pivot = mat[j][j]
        require(pivot > 0, "nonpositive Toeplitz pivot")
        for i in range(j + 1, dim):
            factor = mat[i][j] / pivot
            for k in range(j + 1, dim):
                mat[i][k] -= factor * mat[j][k]
    print(
        "Leech endpoint: all ten doubled-period harmonic constraints admit a positive-definite Toeplitz matrix (margin > 10^-7)."
    )
