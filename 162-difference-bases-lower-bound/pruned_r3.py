"""Nonharmonic cap for every small projected core of an unrestricted line measure."""

from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from maximum_r2 import hi
import verify_r1 as ref

# Frequencies are integers divided by four. Coefficients are normalized below.
ROWS = (
    (0, 19991258),
    (18, 34145686),
    (33, 16758540),
    (43, 13852627),
    (57, 2464906),
    (58, 7032579),
    (69, 2793045),
    (81, 2029908),
    (136, 290606),
    (137, 131213),
    (155, 292676),
    (156, 91582),
    (174, 114097),
    (175, 11274),
)


@lru_cache(None)
def kernel():
    grid, unit = 2000, 10**20
    count = 2640
    values = [ROWS[0][1] * unit] * (count + 1)
    K = sum(F(j, 4) ** 2 * q / 2 for j, q in ROWS)
    for j, q in ROWS[1:]:
        a = F(j, 4 * grid)
        ref.require(a**21 / factorial(21) < F(1, unit), "pruning kernel rotation error")
        c = int(
            unit * sum((-1) ** k * a ** (2 * k) / factorial(2 * k) for k in range(11))
        )
        s = int(
            unit
            * sum(
                (-1) ** k * a ** (2 * k + 1) / factorial(2 * k + 1) for k in range(10)
            )
        )
        x, y = unit, 0
        for n in range(count + 1):
            values[n] += q * x
            x, y = (x * c - y * s) // unit, (x * s + y * c) // unit
    mass = sum(q for j, q in ROWS)
    shift = max(
        F(0), -F(min(values), unit) + F(12 * count * mass, unit) + K / (4 * grid**2)
    )
    norm = mass + shift
    return (
        (ROWS[0][1] + shift) / norm,
        [(F(j, 4), F(q) / norm) for j, q in ROWS[1:]],
        hi(K / norm),
    )


@lru_cache(None)
def pruned_cap(c):
    zero, rows, K = kernel()
    b = 1 - 2 / c
    return [
        (
            hi(
                zero
                + sum(w * ref.sqrt_up(b + 2 * ref.sinc_upper(t) / c) for t, w in rows)
            ),
            K,
        )
    ]


@lru_cache(None)
def overlap_polys():
    import json
    from pathlib import Path

    data = json.loads(Path(__file__).with_name("overlap_kernels_r3.json").read_text())
    grid, unit = 1000, 10**20
    count = 1201
    ref.require(
        F(1, 2) + ref.certify_period()[1] < F(count, grid), "centered clique span"
    )
    tables = {}
    out = []
    for level, zer, rows in data:
        vals = [zer * unit] * (count + 1)
        K = sum(abs(q) * F(j, 4) ** 2 / 2 for j, q in rows)
        err = F(12 * (count + 1) * sum(abs(q) for _, q in rows), unit) + K / (
            4 * grid**2
        )
        for j, q in rows:
            if j not in tables:
                t = F(j, 4 * grid)
                ref.require(
                    t**21 / factorial(21) < F(1, unit), "overlap rotation remainder"
                )
                cs = int(
                    unit
                    * sum(
                        (-1) ** k * t ** (2 * k) / factorial(2 * k) for k in range(11)
                    )
                )
                sn = int(
                    unit
                    * sum(
                        (-1) ** k * t ** (2 * k + 1) / factorial(2 * k + 1)
                        for k in range(10)
                    )
                )
                x, y = unit, 0
                table = []
                for _ in range(count + 1):
                    table.append(x)
                    x, y = (x * cs - y * sn) // unit, (x * sn + y * cs) // unit
                tables[j] = table
            vals = [v + q * b for v, b in zip(vals, tables[j])]
        shift = max(
            F(0), err - F(min(vals), unit), level + err - F(min(vals[383:1016]), unit)
        )
        out.append(
            (
                (zer + shift) / level,
                [(F(j, 4), F(q, level)) for j, q in rows],
                hi(K / level),
            )
        )
    return out


@lru_cache(None)
def overlap_caps(c):
    from maximum_r2 import lo

    b = 1 - 2 / c
    return [
        (
            hi(
                z
                + sum(
                    abs(w) * ref.sqrt_up(b + 2 * ref.sinc_upper(t) / c) for t, w in rows
                )
            ),
            lo(z + sum(w for t, w in rows)),
            k,
        )
        for z, rows, k in overlap_polys()
    ]
