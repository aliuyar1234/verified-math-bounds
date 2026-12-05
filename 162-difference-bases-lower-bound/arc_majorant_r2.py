"""Checked degree-twelve majorants for the doubly covered region of the short circle."""

from fractions import Fraction as F
from math import comb
from functools import lru_cache
import verify_r1 as old

COEFFICIENTS = [
    [621875, -498093, 0, 250756, 151730, 0, 0, 54933, 40909, 0, 0, 15038, 9628],
    [698615, -333246, 169910, 375370, 199630, 0, 0, 67506, 50088, 0, 0, 19004, 12510],
    [
        11095809,
        18118237,
        12828900,
        6608941,
        1940908,
        0,
        0,
        321412,
        215104,
        0,
        0,
        64805,
        40105,
    ],
]


def poly_coeff(q):
    deg = len(q) - 1
    prev = [F(1)] + [F(0)] * deg
    cur = [F(0), F(1)] + [F(0)] * (deg - 1)
    result = [q[0] * x + q[1] * y for x, y in zip(prev, cur)]
    for coeff in q[2:]:
        nxt = [2 * x - y for x, y in zip([F(0)] + cur[:-1], prev)]
        result = [v + coeff * w for v, w in zip(result, nxt)]
        prev, cur = cur, nxt
    return result


def nonnegative(poly, left, right, depth=0):
    n = len(poly) - 1
    # Power coefficients after the affine substitution x=left+(right-left)t.
    b = [
        sum(poly[k] * comb(k, j) * left ** (k - j) for k in range(j, n + 1))
        * (right - left) ** j
        for j in range(n + 1)
    ]
    bern = [
        sum(b[i] * F(comb(j, i), comb(n, i)) for i in range(j + 1))
        for j in range(n + 1)
    ]
    if min(bern) >= 0:
        return
    old.require(depth < 18, "unproved trigonometric majorant")
    mid = (left + right) / 2
    nonnegative(poly, left, mid, depth + 1)
    nonnegative(poly, mid, right, depth + 1)


@lru_cache(maxsize=1)
def validated():
    out = []
    for row in COEFFICIENTS:
        q = [F(x, 10**6) for x in row]
        q[0] += F(1, 1000)
        poly = poly_coeff(q)
        nonnegative(poly, F(-1), F(1))
        poly[0] -= 1
        nonnegative(poly, F(-1), F("-0.14"))
        curvature = old.TH_HI**2 * sum(max(0, x) * j * j for j, x in enumerate(q)) / 2
        out.append((q, curvature))
    # cos(theta*(L-1-.015)) = cos(2pi-theta*(1+.015)).
    z = old.TH * F(".383")
    cup = 1 - z * z / 2 + z**4 / 24 - z**6 / 720 + z**8 / 40320
    old.require(
        2 * old.certify_period()[0] - 1 - F(".015") > F(".383") and cup < F("-.14"),
        "majorant angular cutoff",
    )
    return out


def majorants(c, last):
    from maximum_r2 import hi, lo

    b = 1 - 2 / c
    u = [F(1)] + [old.sqrt_up(b + 2 * old.sinc_at_mode(j) / c) for j in range(1, 13)]
    u[1] = last * old.sqrt_up(old.up(b + 2 * old.sinc_at_mode(1) / c))
    return [
        (
            hi(q[0] + sum(abs(x) * y for x, y in zip(q[1:], u[1:]))),
            lo(sum(q)),
            hi(curve),
        )
        for q, curve in validated()
    ]
