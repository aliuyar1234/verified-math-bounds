"""Directed certificates for the odd pole, diffuse split arcs, and a linear obstruction."""

from fractions import Fraction as F
from math import factorial
from verify_r1 import (
    TH,
    TH_HI,
    down,
    up,
    sqrt_up,
    sinc_upper,
    sinc_at_mode,
    certify_period,
    require,
)


def pole_bounds(c):
    m = 1 / c
    D = up(1 - 2 * m + 2 * m * sinc_at_mode(1))
    # |1-e^(5iu/2)| <= (5/2)|1-e^iu| on the .15 neighborhood.
    beta = 1 - 2 * m + 2 * m * (sinc_upper(5 * TH / 2) + 5 * (TH_HI - TH) / 4)
    return up((beta + F(25, 4) * D) / 2)


def split_bound(c, a, r0, r1, ratio):
    # Exclude a smaller/larger ratio >= ratio for combined mass >= a.
    m = 1 / c
    w = F(".398") - r0 - r1
    t = 5 * TH * w / 2
    floor = down(2 * m * w * (1 - sinc_upper(t) - 5 * (TH_HI - TH) * w / 4))
    D = up(1 - 2 * m + 2 * m * sinc_at_mode(1))
    q = 5 * TH_HI / 2
    # Core/core bound uses sum a_i^2 <= 1; valid also above the quoted a.
    within = q * q * max(r0, r1) ** 2
    # 2 a(1-a) <= 1/2, and the 1/sqrt(2) in |1-exp(i x)| normalization.
    shift = q * (r0 + r1) / 2
    rhs = (1 - a) ** 2 + within + (F(5, 2) * sqrt_up(D / ratio) + shift) ** 2
    return down(floor - rhs)


def spectral_obstruction(all_poles=False):
    c = F("2.4345")
    m = 1 / c
    weights = [(1, F(".05168")), (5, F(".00123")), (7, F(".00021"))]
    end, margin = 12, F(1, 200000)
    if all_poles:
        weights = [(1, F(".05230")), (2, F(".00938"))]
        end, margin = 16, F(1, 1000000)
    mass = sum(a for _, a in weights)
    Llo, Lhi = (2 * z for z in certify_period())
    grid, unit = 1000, 10**20
    count = end * grid
    # sin(t)/t = integral_0^1 cos(ts) ds, so |sinc''| <= 1/3.
    second = 2 * m / 3 + sum(a * (j * Lhi) ** 2 for j, a in weights)

    def table(freq):
        t = freq / grid
        require(
            t < 1 and t**21 / factorial(21) < F(1, unit), "spectral witness rotation"
        )
        cs = int(
            unit * sum((-1) ** k * t ** (2 * k) / factorial(2 * k) for k in range(11))
        )
        sn = int(
            unit
            * sum(
                (-1) ** k * t ** (2 * k + 1) / factorial(2 * k + 1) for k in range(10)
            )
        )
        x, y = unit, 0
        out = []
        for _ in range(count + 1):
            out.append((x, y))
            x, y = (x * cs - y * sn) // unit, (x * sn + y * cs) // unit
        return out

    sine = table(F(1))
    waves = [table(j * Llo) for j, a in weights]
    rot_err = F(12 * (count + 1), unit)
    # First positive frequency >=1/grid. The interval for L adds phase error.
    er = 2 * m * grid * rot_err + sum(
        a * (rot_err + end * j * (Lhi - Llo)) for j, a in weights
    )
    low = F(1)
    for k in range(1, count + 1):
        sf = F(grid * sine[k][1], k * unit)
        v = (
            1
            - 2 * m
            + 2 * m * sf
            - sum(a * (1 - F(tab[k][0], unit)) for (_, a), tab in zip(weights, waves))
        )
        low = min(low, v - er)
    require(
        low - second / (8 * grid**2) > margin,
        "nonnegative spectrum on the compact interval",
    )
    require(1 - 2 * m - 2 * mass - 2 * m / end > 0, "nonnegative spectrum on the tail")
    require(0 < mass < 1 - 2 * m, "positive probability witness")
    return mass


if __name__ == "__main__":
    print("pole caps", pole_bounds(F("2.4345")), pole_bounds(F("2.434654377")))
    for r in [".0001", ".001", ".002", ".005", ".01"]:
        print(
            r,
            [
                (
                    n,
                    float(
                        split_bound(F("2.434654377"), F(".4"), F(r), F(r), F(n, 1000))
                    ),
                )
                for n in [15, 20, 30, 50, 100]
            ],
        )
    print("PSD-only witness", spectral_obstruction())


def frozen_neighbor_checks(data):
    """Lower F_.05 for every center, including centers between bin nodes."""
    import itertools
    from verify_r2 import d_lower

    scale = 10**14
    N = 1024
    Llo, Lhi = (2 * z for z in certify_period())
    half_gap = F(".025")
    weights = data["circle"]
    atom = 623141788
    size = len(weights)
    require(size % N == 0, "whole projected cells")
    norm = atom + Lhi * sum(weights) / size
    circle = [
        int(
            scale
            * (
                (atom if j == 0 else 0)
                + Llo * sum(weights[j * size // N : (j + 1) * size // N]) / size
            )
            / norm
        )
        for j in range(N)
    ]
    knots = data["real"]
    K = len(knots) - 1
    ints = [0] + list(itertools.accumulate(x + y for x, y in zip(knots, knots[1:])))
    a = 626600000 * 2 * K
    den = a + ints[-1]
    line = []
    for j in range(N):
        first = min(K, -((-j * Lhi * K) // N))
        end = min(K, ((j + 1) * Llo * K) // N)
        line.append(
            (scale * ((a if j == 0 else 0) + max(0, ints[end] - ints[first]))) // den
        )
    kernel = []
    for j in range(N):
        k = min(j, N - j)
        low = (k - 1) * Llo / N - half_gap
        safe = (k + 1) * Lhi / N < Llo - 1 - half_gap
        kernel.append(int(scale * d_lower(low)) if safe and low > 0 else 0)
    out = []
    for mass in (circle, line):
        bound = min(
            sum(a * kernel[(j - i) % N] for j, a in enumerate(mass)) for i in range(N)
        )
        out.append(F(bound, scale**2))
    return out


def all_remote_poles(c):
    """Bound the union of *all* nonzero real wells, including even translates."""
    a = F(".3")
    lo, hi = (2 * z for z in certify_period())
    m = 1 / c
    # Average the sinc Taylor majorant at theta+s for |s|<=a.
    ave = sum(
        (-1) ** k
        * ((TH + a) ** (2 * k + 1) - (TH - a) ** (2 * k + 1))
        / (2 * a * (2 * k + 1) * factorial(2 * k + 1))
        for k in range(17)
    )
    ave += (TH_HI - TH) / 2
    budget = up(1 - 2 * m + 2 * m * ave)

    def sinc4(z):
        return 1 - z * z / 6 + z**4 / 120

    def weight(j):
        # The first eligible absolute well. On all subsequent wells the
        # sinc envelope is bounded using monotonicity up to pi and 1/pi later.
        end = a * (j * lo + F(".15"))
        require(end < 1 and sinc4(end) > F(1, 3), "remote sinc tail")
        lower = 1 - sinc4(end)
        for k in range(-150, 150):
            left = F(k, 1000)
            right = F(k + 1, 1000)
            z = TH * max(F(0), left, -right)
            cos_up = 1 - z * z / 2 + z**4 / 24
            ws = a * (j * lo + left)
            lower = min(lower, 1 - cos_up * sinc4(ws))
        return down(lower)

    v1, v2 = weight(1), weight(2)
    require(0 < v1 < v2 and hi < 2, "ordered remote costs")
    return up((budget + (v2 - v1) * pole_bounds(c)) / v2)
