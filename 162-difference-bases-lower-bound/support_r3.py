"""Checked one-body Fourier polynomials on physical supports of length one."""

from fractions import Fraction as F
from math import factorial
from functools import lru_cache
from pathlib import Path
import json
import verify_r1 as ref
from maximum_r2 import hi

GRID = 2000
UNIT = 10**22


def frequencies(j):
    return (F(j, 2), F(j, 2)) if j > 0 else (-j * ref.TH, -j * ref.TH_HI)


@lru_cache(None)
def rotation(j):
    a, b = frequencies(j)
    t = a / GRID
    ref.require(0 < t < 1 and t**21 / factorial(21) < F(1, UNIT), "rotation remainder")
    c = int(UNIT * sum((-1) ** k * t ** (2 * k) / factorial(2 * k) for k in range(11)))
    s = int(
        UNIT
        * sum((-1) ** k * t ** (2 * k + 1) / factorial(2 * k + 1) for k in range(10))
    )
    v, w = UNIT, 0
    table = [(v, w)]
    for _ in range(GRID + 4):
        v, w = (v * c - w * s) // UNIT, (w * c + v * s) // UNIT
        table.append((v, w))
    err = F(12 * (GRID + 4), UNIT) + 2 * (b - a)
    return table, err


@lru_cache(None)
def polynomials():
    data = json.loads(Path(__file__).with_name("support_kernels_r3.json").read_text())
    out = []
    ref.require(len(data) == 25 and GRID % 50 == 0, "complete support-position cover")
    for i, (zer, rows) in enumerate(data):
        ref.require(all(len(v) == 3 and v[0] for v in rows), "nonzero frequencies")
        amp = [ref.sqrt_up(F(b * b + c * c, 10**16)) for _, b, c in rows]
        K = sum(z * frequencies(w[0])[1] ** 2 / 2 for w, z in zip(rows, amp))
        err = sum((abs(b) + abs(c)) * rotation(j)[1] / 10**8 for j, b, c in rows)
        left = -(i + 1) * GRID // 50 - 2
        right = GRID - i * GRID // 50 + 2
        vals = [zer * UNIT] * (right - left + 1)
        for j, b, c in rows:
            tab = rotation(j)[0]
            for k, t in enumerate(range(left, right + 1)):
                x, y = tab[abs(t)]
                vals[k] += b * x + c * (y if t >= 0 else -y)
        # Interpolation error <= sup |P''| h^2/8, including negative values.
        shift = max(F(0), -F(min(vals), UNIT * 10**8) + err + K / (4 * GRID**2))
        norm = F(zer + sum(b for _, b, c in rows), 10**8) + shift
        ref.require(norm > 0, "positive normalized value at seed barycenter")
        out.append(
            (
                (F(zer, 10**8) + shift) / norm,
                [(j, z / norm) for (j, _, _), z in zip(rows, amp)],
                hi(K / norm),
            )
        )
    return out


@lru_cache(None)
def u(c, j):
    a, b = frequencies(j)
    return ref.sqrt_up(1 - 2 / c + 2 * (ref.sinc_upper(a) + (b - a) / 2) / c)


@lru_cache(None)
def support_caps(c, last):
    first = last * ref.sqrt_up(ref.up(1 - 2 / c + 2 * ref.sinc_at_mode(1) / c))
    return [
        (hi(z + sum(w * (first if j == -1 else u(c, j)) for j, w in rows)), K)
        for z, rows, K in polynomials()
    ]
