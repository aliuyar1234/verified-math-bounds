"""Exact rows for two book scores. Use --discover for optional numerical basis discovery."""

from fractions import Fraction
from math import gcd, lcm

NAMES = (
    "n t N a F z p g M o L O H y k0 k1 k2 k3 "
    "Bm Bb Bc Bd Brho Bh0 Bh1 Br Bv BU BK BD Bs Bq "
    "Cm Cb Cc Cd Crho Ch0 Ch1 Cr Cv "
    "Em Eb Ec Ed Erho Eh0 Eh1 Er Ev h"
).split()


def system():
    rows = {}

    def add(name, terms):
        assert name not in rows and set(terms) <= set(NAMES)
        rows[name] = tuple(terms.get(k, 0) for k in NAMES)

    add("A.N", dict(N=1, n=-1))
    add("B.N", dict(M=1, n=-1))
    add("A.top", dict(t=1, N=-3, a=1, p=1, g=1))
    add("A.arcs", dict(a=1, F=-1, p=-5, g=-3, z=4))
    add("B.top", dict(t=1, M=-3, o=2, L=1))
    add("E.equal", dict(o=1, L=2, O=-1, H=-2))
    add("E.competes", dict(M=8, O=2, H=3, N=-8, a=-2, F=-1, z=-1))

    for P in ("B", "C", "E"):

        def local(name, fixed, **params):
            add(P + "." + name, fixed | {P + k: v for k, v in params.items()})

        # The prefix consists of o ordinary backs in B, all a backs in C,
        # and O ordinary plus H marked backs in E.
        prefix = {"B": dict(o=1), "C": dict(a=1), "E": dict(O=1, H=1)}[P]

        def pref(scale, **extra):
            return {k: v * scale for k, v in prefix.items()} | extra

        local("packing", pref(1, n=-1), m=1)
        local("size", {}, b=1, m=-1)
        local("roots", {}, r=1, rho=-1)
        local("private", {}, v=1, h0=-1)
        local("tail", {}, h1=1, d=-1)
        local("private-count", {}, rho=1, h0=1, d=1, c=-1)
        cut = {
            "B": dict(M=-108, o=-144, L=-108),
            "C": dict(N=-108, a=-144, F=36, z=-36),
            "E": dict(M=-108, O=-144, H=-108),
        }[P]
        local("cut", cut | dict(t=72), b=-100, c=58, rho=-13, h0=-2, v=8)
        gain = dict(q=1) if P == "B" else {}
        local("default", pref(-3, t=1), m=-3, c=2, r=-1, v=-1, **gain)
        residual = [
            dict(b=1, c=-3, d=2, h1=-1, rho=1, h0=1),
            dict(b=1, c=-2, d=-3, h1=1),
        ]
        for i, rs in enumerate(residual, 1):
            if P == "B":
                local("res" + str(i), pref(-3, t=1), m=-3, **rs)
            elif P == "C":
                local("count" + str(i), pref(-3, t=1, F=1, k1=1, k3=-1), m=-3, **rs)
                local("repair" + str(i), dict(t=1, n=-5, a=2, F=1), m=2, **rs)
            else:
                fixed = dict(t=2, O=-6, H=-4, h=-1)
                local("flex" + str(i), fixed, m=-6, **{k: 2 * v for k, v in rs.items()})
    add("B.rotation", dict(Bv=5, BU=-1, Bq=-3, Bc=-4, Br=4, Bd=4, Bs=-1))
    add("B.triplets", dict(BD=1, Bd=-1))
    add("B.threepages", dict(Bs=1, BK=-3))
    add("B.release", dict(BD=1, BK=-1))
    add(
        "B.score",
        dict(N=-8, a=-2, F=-1, z=-1, o=8, Bm=8, Bc=2, Br=1, BU=1, BK=1, Bd=1, BD=-1),
    )
    add("C.hits", dict(y=1, Cb=1, Cm=-1))
    add("E.hits", dict(h=1, Eb=2, Em=-2))
    add(
        "E.retain",
        dict(N=-16, a=-4, F=-2, z=-2, O=16, H=22, Em=16, Ec=4, Er=2, Ed=2, h=-3),
    )
    add("C.retain", dict(N=-8, a=6, F=-1, z=-1, Cm=8, Cc=2, Cr=1, Cd=1, k0=3, k1=2))
    # Four repair purchases per disjoint witness can be financed by the
    # one-point promotion of its heavy marked back, counted in half-units.
    repair = [2 * x for x in rows["C.retain"]]
    for k, v in dict(
        t=1, a=-3, Cm=-3, Cb=1, Cc=-2, Cd=-3, Ch1=1, k0=1, k1=2, k2=2, k3=2
    ).items():
        repair[NAMES.index(k)] += v
    rows["C.score-repair"] = tuple(repair)
    for sign, tag in ((1, "+"), (-1, "-")):
        add(
            "C.blocks" + tag,
            {k: sign * v for k, v in dict(k0=1, k1=1, k2=1, k3=1, F=-1).items()},
        )
        add(
            "C.edges" + tag,
            {k: sign * v for k, v in dict(k1=1, k2=2, k3=3, y=-1).items()},
        )
    return rows


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def solve_exact(matrix, values):
    """Gauss-Jordan on a consistent full-column-rank rectangular basis."""
    M = [
        [Fraction(x) for x in row] + [Fraction(y)]
        for row, y in zip(matrix, values, strict=True)
    ]
    width = len(M[0]) - 1
    pivot = 0
    for j in range(width):
        i = next((k for k in range(pivot, len(M)) if M[k][j]), None)
        if i is None:
            continue
        M[pivot], M[i] = M[i], M[pivot]
        d = M[pivot][j]
        M[pivot] = [x / d for x in M[pivot]]
        for k, r in enumerate(M):
            if k != pivot and r[j]:
                v = r[j]
                M[k] = [x - v * y for x, y in zip(r, M[pivot])]
        pivot += 1
    assert pivot == width and all(not any(r) for r in M[pivot:])
    return [r[-1] for r in M[:width]]


def integers(v):
    den = lcm(*(x.denominator for x in v))
    ints = [int(x * den) for x in v]
    div = gcd(*ints)
    return tuple(x // div for x in ints)


def discover():
    from scipy.optimize import linprog

    R = system()
    mat = list(R.values())
    w = len(NAMES)
    opt = linprog(
        [0, -1] + [0] * (w - 2),
        A_ub=mat,
        b_ub=[0] * len(R),
        bounds=[(1, 1)] + [(0, None)] * (w - 1),
        method="highs-ds",
    )
    assert opt.success
    active = [r for r, gap in zip(mat, opt.ineqlin.residual) if abs(gap) < 1.0e-7]
    eye = [[int(i == j) for j in range(w)] for i in range(w)]
    eq = [eye[0]] + active + [r for r, x in zip(eye, opt.x) if x < 1.0e-8]
    point = solve_exact(eq, [1] + [0] * (len(eq) - 1))
    chosen = [i for i, v in enumerate(opt.ineqlin.marginals) if v < -1.0e-8]
    flat = [j for j in range(2, w) if opt.lower.marginals[j] < 1.0e-8]
    ds = solve_exact(
        [[mat[i][j] for i in chosen] for j in [1, 0] + flat],
        [1, -point[1]] + [0] * len(flat),
    )
    weights = dict(zip([list(R)[i] for i in chosen], integers(ds)))
    print("value", point[1], float(point[1]))
    print("weights", weights)
    print("point", integers(point))
    verify(weights, integers(point))


def verify(weights, ray):
    R = system()
    assert len(ray) == len(NAMES) and min(ray) >= 0 and ray[0] > 0
    assert all(type(v) is int and v > 0 for v in weights.values())
    assert all(dot(row, ray) <= 0 for row in R.values())
    total = [sum(k * R[s][i] for s, k in weights.items()) for i in range(len(NAMES))]
    assert total[1] > 0 and min(total[2:]) >= 0
    assert Fraction(-total[0], total[1]) == Fraction(ray[1], ray[0])
    print(
        "Combined nonzero coefficients", dict((s, x) for s, x in zip(NAMES, total) if x)
    )
    return Fraction(ray[1], ray[0])


WEIGHTS = {
    "A.N": 40452373229,
    "B.N": 8762311008,
    "A.top": 6224329175,
    "A.arcs": 1244865835,
    "B.top": 3059692680,
    "E.equal": 1223877072,
    "E.competes": 800569440,
    "B.packing": 18796248441,
    "B.roots": 2266954122,
    "B.private": 2827897780,
    "B.tail": 760287272,
    "B.cut": 50994878,
    "B.default": 4336882579,
    "B.res1": 2929887536,
    "B.res2": 2169600264,
    "C.packing": 803226784,
    "C.roots": 683828208,
    "C.private": 922625360,
    "C.tail": 276787608,
    "C.cut": 21708832,
    "C.default": 1096296016,
    "C.count1": 515584760,
    "C.repair1": 450458264,
    "C.repair2": 483021512,
    "E.packing": 834318936,
    "E.roots": 54156168,
    "E.private": 45784200,
    "E.tail": 42383088,
    "E.cut": 4447608,
    "E.default": 81365064,
    "E.flex1": 55987536,
    "E.flex2": 34795992,
    "B.rotation": 220205155,
    "B.triplets": 660615465,
    "B.threepages": 220205155,
    "B.release": 528492372,
    "B.score": 1189107837,
    "C.hits": 515584760,
    "E.hits": 131596872,
    "E.retain": 13604448,
    "C.score-repair": 206233904,
    "C.edges+": 515584760,
    "C.blocks-": 1443637328,
}

RAY = (
    40934720559,
    111473815917,
    40934720559,
    9842015829,
    2400366174,
    0,
    1488329931,
    0,
    40934720559,
    3195963913,
    4938417934,
    4950396321,
    4061201730,
    2861973696,
    969379326,
    0,
    1430986848,
    0,
    37738756646,
    31826193744,
    9706713108,
    541210884,
    2129760732,
    5953319724,
    541210884,
    2129760732,
    5953319724,
    0,
    541210884,
    541210884,
    1623632652,
    0,
    31092704730,
    28230731034,
    8810390706,
    839985018,
    0,
    6290435652,
    839985018,
    0,
    6290435652,
    31923122508,
    28444089123,
    7606760901,
    1241194953,
    3883176042,
    0,
    1241194953,
    3883176042,
    0,
    6958066770,
)

if __name__ == "__main__":
    import sys

    if "--discover" in sys.argv:
        discover()
    else:
        bound = verify(WEIGHTS, RAY)
        assert bound == Fraction(37157938639, 13644906853)
        print("Certified optimum", bound)
        print("Integer ray", RAY)
        print("Rows", len(system()), "positive weights", len(WEIGHTS))
