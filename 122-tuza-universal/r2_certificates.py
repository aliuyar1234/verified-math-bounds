"""Find LP bases numerically and verify every coefficient over the rationals."""

from fractions import Fraction as F
from math import lcm
import numpy as np
from scipy.optimize import linprog

NAMES = "n t a m b c d rho h0 h1 r v f p g x z".split()


def row(**kw):
    assert set(kw) <= set(NAMES)
    return [kw.get(k, 0) for k in NAMES]


def rows():
    return [
        row(t=1, n=-3, a=1, p=1, g=1),
        row(a=1, f=-1, p=-5, g=-3, z=4),
        row(
            t=72,
            n=-108,
            a=-144,
            b=-100,
            c=58,
            rho=-19,
            h0=-2,
            r=6,
            v=8,
            f=36,
            x=27,
            z=-36,
        ),
        row(t=1, a=-3, m=-3, b=1, c=-3, d=2, h1=-1, rho=1, h0=1),
        row(t=1, a=-3, m=-3, b=1, c=-2, d=-3, h1=1),
        row(t=2, a=-6, m=-6, b=2, c=-6, d=4, h1=-2, rho=2, h0=2, f=2, x=-1),
        row(t=1, a=-3, m=-3, c=2, r=-1, v=-1),
        row(r=1, rho=-1),
        row(v=1, h0=-1),
        row(a=1, m=1, n=-1),
        row(h1=1, d=-1),
        row(n=-8, a=6, m=8, c=2, r=1, f=-1, d=1, z=-1),
    ]


def exact(values):
    return [F(float(x)).limit_denominator(10**8) for x in values]


def solve(system, verbose=False):
    width = len(system[0])
    objective = [0, -1] + [0] * (width - 2)
    res = linprog(
        objective,
        A_ub=np.asarray(system, float),
        b_ub=np.zeros(len(system)),
        bounds=[(1, 1)] + [(0, None)] * (width - 1),
        method="highs",
    )
    assert res.success, res.message
    pt = exact(res.x)
    du = exact(-res.ineqlin.marginals)
    assert all(x >= 0 for x in pt + du) and all(
        sum(x * y for x, y in zip(r, pt)) <= 0 for r in system
    )
    coef = [sum(x * y for x, y in zip(du, col)) for col in zip(*system)]
    assert coef[:2] == [-pt[1], 1] and min(coef[2:]) >= 0
    if verbose:
        den = lcm(*(x.denominator for x in pt))
        print("point", tuple(int(x * den) for x in pt))
        den = lcm(*(x.denominator for x in du), *(x.denominator for x in coef))
        print("weights", tuple(int(x * den) for x in du))
        print("sum", tuple(int(x * den) for x in coef))
    return pt[1], float(pt[1])


def check_published_certificate():
    weights = (550, 110, 3, 0, 138, 81, 180, 105, 156, 528, 24, 114)
    ray = (3115, 8535, 675, 2440, 2214, 648, 54, 0, 486, 54, 0, 486, 0, 135, 0, 0, 0)
    system = rows()

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b, strict=True))

    combined = tuple(dot(weights, column) for column in zip(*system))
    assert combined == (-3414, 1246, 0, 0, 0, 0, 0, 0, 0, 0, 57, 0, 46, 0, 220, 0, 218)
    assert all(dot(r, ray) == 0 for r in system)
    assert F(ray[1], ray[0]) == F(1707, 623)
    print("Published integer dual", weights)
    print("Coefficient sum", combined)
    print("Published primal ray", ray)


def stages():
    from r1_certificates import final_rows

    old = list(zip(*(final_rows(*(int(i == j) for i in range(19))) for j in range(19))))
    residual = [
        -3 if i in (2, 3) else 1 if i in (1, 4) else -2 if i == 5 else 0
        for i in range(19)
    ]
    for name, system in (
        ("Round 1", old),
        ("Round 1 plus hypothetical residual factor two", old + [residual]),
        (
            "Round 1 with eight instead of nine in the conflict bound",
            [
                list(r[:11]) + [-8] + list(r[12:]) if i == 5 else r
                for i, r in enumerate(old)
            ],
        ),
        (
            "R2 without the flexible marked-block residual cover",
            rows()[:5] + rows()[6:],
        ),
        (
            "R2 using the old top rotation and z <= p",
            [row(a=1, f=-1, p=-7, g=-6) if i == 1 else y for i, y in enumerate(rows())]
            + [row(z=1, p=-1)],
        ),
        ("R2", rows()),
        (
            "R2 plus hypothetical residual factor two",
            rows() + [row(t=1, a=-3, m=-3, b=1, c=-2)],
        ),
    ):
        result, _ = solve(system)
        print(name, result)


if __name__ == "__main__":
    check_published_certificate()
    stages()
