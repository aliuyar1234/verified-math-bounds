"""Exact certificate for unrestricted difference bases. Python standard library only.

All proof decisions use integers or Fraction. Decimals printed at the end are
for display. See R1_REPORT.md for the inequalities this program verifies.
"""

from fractions import Fraction as F
from math import factorial, isqrt
from itertools import combinations

C = F("2.434478")
TH = F("4.493409457909")
TH_HI = TH + F(1, 10**12)
M = 1 / C
B = 1 - 2 * M
DEN = 10**18


def require(truth, explanation):
    if not truth:
        raise ArithmeticError(explanation)


def up(x):
    return F(-((-x.numerator * DEN) // x.denominator), DEN)


def down(x):
    return F((x.numerator * DEN) // x.denominator, DEN)


def sqrt_up(x):
    require(x >= 0, "square root requires a nonnegative argument")
    s = isqrt(x.numerator * DEN**2 // x.denominator)
    return F(s + 1, DEN)


def sinc_upper(x):
    # Taylor polynomial through degree 160 for sin(x), divided by x.
    term = F(1)
    total = term
    for n in range(1, 80):
        term *= -x * x / ((2 * n) * (2 * n + 1))
        total += term
    return up(total + abs(x) ** 160 / factorial(161))


def one_minus_cos_lower(x):
    require(0 < x < 1, "small positive angle required")
    return down(x * x / 2 - x**4 / 24)


WEIGHTS = (66, 174, 260, 260, 174, 66)
Q = [
    F(
        (1 if j == 0 else 2) * sum(a * b for a, b in zip(WEIGHTS, WEIGHTS[j:])),
        sum(WEIGHTS) ** 2,
    )
    for j in range(len(WEIGHTS))
]


def sinc_at_mode(k):
    # sinc(x) = integral_0^1 cos(tx) dt, hence its Lipschitz constant is 1/2.
    return up(sinc_upper(k * TH) + k * (TH_HI - TH) / 2)


def certify_period():
    def root_function(x):
        sine = sum(
            (-1) ** k * x ** (2 * k + 1) / factorial(2 * k + 1) for k in range(35)
        )
        cosine = sum((-1) ** k * x ** (2 * k) / factorial(2 * k) for k in range(36))
        err = (1 + x) * x**71 / factorial(71)
        return sine - x * cosine, err

    g, e = root_function(TH)
    require(g - e > 0, "left root bracket")
    g, e = root_function(TH_HI)
    require(g + e < 0, "right root bracket")

    # Machin arctangent series with the alternating-series remainder.
    def atan_bounds(x):
        lo = sum((-1) ** k * x ** (2 * k + 1) / (2 * k + 1) for k in range(24))
        return lo, lo + x**49 / 49

    a0, a1 = atan_bounds(F(1, 5))
    b0, b1 = atan_bounds(F(1, 239))
    pi_lo = 16 * a0 - 4 * b1
    pi_hi = 16 * a1 - 4 * b0
    half_lo = F("0.699155659642")
    half_hi = F("0.699155659644")
    require(half_lo < pi_lo / TH_HI and pi_hi / TH < half_hi, "half period bracket")
    return half_lo, half_hi


DELTA = up(B + 2 * M * sinc_at_mode(1))
U_HIGH = [F(1)] + [sqrt_up(B + 2 * M * sinc_at_mode(k)) for k in range(1, len(Q))]
KAPPA = TH_HI**2 * sum(k * k * q for k, q in enumerate(Q)) / 2


def variance_numerator(r, delta):
    return up(
        16 * M * r**3 / 3 + (2 * r) ** 2 * delta / one_minus_cos_lower(2 * TH * r)
    )


def hard_upper(s, delta, u):
    return up((u + sqrt_up(u * u + 2 * KAPPA * variance_numerator(s, delta))) / 2)


def branch_tests(t, p, r, s, delta, u, subdivisions):
    """Return rational upper bounds for each possible seed variance."""
    require(0 < p < 1 and 2 * t <= s and max(2 * t, 2 * s, r) < F(1, 4), "arc geometry")
    require(KAPPA * r * r < 1, "soft window must be majorized by Q")
    v_max = up(variance_numerator(t, delta) / (2 * p * p))
    gamma = min(1 / r**2, 1 / (2 * t) ** 2) - KAPPA
    require(gamma > 0, "positive variance correction")
    a_max = hard_upper(t, delta, u)
    near = hard_upper(s, delta, u)
    require(max(a_max, near) < 1, "proper upper mass bound")
    results = []
    for i in range(subdivisions):
        vl = v_max * i / subdivisions
        vh = v_max * (i + 1) / subdivisions
        rho = sqrt_up(r * r + vh)
        e = down(p * r * r / rho**2)
        dist = s - rho
        require(e > 0 and dist > 0, "far region separation")
        base = up(F(8, 3) * M * rho / e)
        remote = u if KAPPA * rho * rho < 1 else F(1)
        eta = sqrt_up(rho * rho + vh)
        e2 = down(p * rho * rho / (eta * eta))
        if dist > eta:
            remote = min(
                remote,
                up(
                    (F(8, 3) * M * eta + delta / one_minus_cos_lower(TH * (dist - eta)))
                    / e2
                ),
            )
        charge = up(
            delta
            * max(
                1 / one_minus_cos_lower(TH * r),
                (1 + remote / e) / one_minus_cos_lower(TH * dist),
            )
        )
        results.append((base, charge, down(2 * p * p * vl * gamma)))

    def excluded(ell):
        if not (0 <= ell <= u):
            return False
        for base, charge, discount in results:
            if ell < base:
                return False
            correction = max(0, discount - (u - ell) * a_max)
            if (
                near * ell + (1 - near) * base + charge - correction
                >= B + F(4, 3) * M * r
            ):
                return False
        return True

    return excluded


STEPS = [
    (".00600533", ".01984090"),
    (".00732894", ".01796013"),
    (".00809642", ".01984090"),
    (".00894427", ".02191863"),
]


def recover_window_weights():
    # Minimize w^T T w subject to sum(w)=1 in the space of symmetric
    # six-vectors. Solve T w = constant using exact Gaussian elimination.
    gram = [
        [U_HIGH[abs(i - j)] + U_HIGH[abs(i - (5 - j))] for j in range(3)] + [F(1)]
        for i in range(3)
    ]
    for i in range(3):
        pivot = gram[i][i]
        require(pivot != 0, "nonsingular Fourier system")
        gram[i] = [x / pivot for x in gram[i]]
        for k in range(3):
            if k != i:
                multiple = gram[k][i]
                gram[k] = [x - multiple * y for x, y in zip(gram[k], gram[i])]
    w = [row[-1] for row in gram]
    scale = 2 * sum(w)
    first, second = (int(1000 * x / scale) for x in w[:2])
    third = 500 - first - second
    return (first, second, third, third, second, first)


def run_dual():
    require(
        (C - F("0.00001074") - 2) ** 2 * (1 + TH**2) > 4, "explicit gain over Leech"
    )
    require(recover_window_weights() == WEIGHTS, "recovered rational window")
    require(sum(Q) == 1 and min(Q) > 0, "normalized positive Fourier coefficients")
    require(0 < DELTA < F(1, 1000), "positive small deficit")
    for branch in range(4):
        # Partition |mu_hat(1)| / sqrt(DELTA). The denominator is an upper
        # bound for the real deficit, so the four closed ranges cover it.
        frac_low, frac_high = F(branch, 4), F(branch + 1, 4)
        delta = up(DELTA * (1 - frac_low**2))
        u = up(
            Q[0]
            + Q[1] * frac_high * sqrt_up(DELTA)
            + sum(q * g for q, g in zip(Q[2:], U_HIGH[2:]))
        )
        t = F(".00492077")
        p = down(B + 2 * M * t - delta / one_minus_cos_lower(TH * t))
        trace = []
        for rt, st in STEPS:
            r, s = F(rt), F(st)
            test = branch_tests(t, p, r, s, delta, u, 24)
            if test(u):
                trace.append("contradiction")
                break
            # Use monotonicity above max(base). Find a successful lower bound
            # on a coarse grid, then approach the upper zero by exact bisection.
            low = next(
                (u * j / 100 for j in range(99, 0, -1) if test(u * j / 100)), None
            )
            require(low is not None, "could not certify a seed lower bound")
            high = u
            for _ in range(24):
                mid = (low + high) / 2
                if test(mid):
                    low = mid
                else:
                    high = mid
            p = down(low)
            require(test(p), "propagated seed")
            t = r
            trace.append(f"{float(p):.9f}")
        require(trace[-1] == "contradiction", "terminal Fourier cap was not excluded")
        print(f"first-mode branch {branch + 1}: " + ", ".join(trace))
    print(f"|A|^2/n > {C} = {float(C):.8f} for every positive n")


def audit_modes(
    weights, atom_weight, span_lo, span_hi, cost, mass_error=F(0), modes=None
):
    """Independent outward enclosure of the five Fourier modes used in the dual.

    Node j stands for the left edge of cell j. Its exact weight is the whole
    cell mass, so the quadrature error is bounded by the phase width of a cell.
    Integer complex rotations avoid trusting a floating-point trigonometric call.
    """
    from math import factorial

    size = len(weights)
    fixed = 10**22
    total = sum(weights) + atom_weight
    results = []
    for k in range(1, 6):
        angle = k * TH * span_lo / size
        if angle > 1:
            return None
        cosine = sum((-1) ** j * angle ** (2 * j) / factorial(2 * j) for j in range(13))
        sine = sum(
            (-1) ** j * angle ** (2 * j + 1) / factorial(2 * j + 1) for j in range(12)
        )
        if angle**25 / factorial(25) > F(1, fixed):
            return None
        cr, si = int(fixed * cosine), int(fixed * sine)
        x, y = fixed, 0
        re, im = atom_weight * fixed, 0
        for w in weights:
            re += w * x
            im += w * y
            x, y = (x * cr - y * si) // fixed, (x * si + y * cr) // fixed
        # At radius <= 2 the componentwise floor and the error in the rotation
        # entries together cost < 12/fixed per step in Euclidean distance.
        if 12 * size >= fixed:
            return None
        err = (
            F(12 * size, fixed)
            + k * (TH_HI * span_hi - TH * span_lo)
            + k * TH_HI * span_hi / size
            + mass_error
        )
        if modes is not None:
            modes[k] = (F(re, fixed * total), F(im, fixed * total), err)
        modulus = sqrt_up(F(re * re + im * im, (fixed * total) ** 2)) + err
        # Taylor in verify_r1 returns an upper bound; subtract twice the exact
        # Taylor remainder and one unit of the upward rounding to bound below.
        arg = k * TH
        sinc_lo = (
            sinc_upper(arg)
            - 2 * arg**160 / factorial(161)
            - F(1, 10**18)
            - k * (TH_HI - TH) / 2
        )
        results.append(1 - 2 / cost + 2 * sinc_lo / cost - modulus**2)
    return min(results)


def check_finite():
    cases = [
        (1, (0, 1)),
        (3, (0, 1, 3)),
        (6, (0, 1, 4, 6)),
        (7, (0, 1, 4, 6, 7)),
        (6, (-91, -90, -87, -85, 10**18)),
        (12, (0, 1, 4, 7, 10, 12)),
    ]
    for n, marks in cases:
        r = [sum(1 for x in marks if x + i in marks) for i in range(n + 1)]
        require(min(r) >= 1, "invalid ruler")
        # Uniform thickening gives linear interpolation between these values.
        require(
            F(n * min(r), len(marks) ** 2) < 1 / C, "finite ruler violates the theorem"
        )
        require(F(len(marks) ** 2, n) > C, "ratio test")
    # Zero-th layer of the Google DeepMind public notebook (pinned in report).
    inner = (
        0,
        1,
        70,
        83,
        255,
        297,
        384,
        391,
        550,
        555,
        647,
        656,
        710,
        996,
        1020,
        1232,
        1257,
        1272,
        1452,
        1456,
        1536,
        1614,
        1745,
        1765,
        1948,
        2047,
        2150,
        2188,
        2214,
        2395,
        2407,
        2585,
        2612,
        2628,
        2739,
        2758,
        2858,
        2902,
        2974,
        3006,
        3027,
        3245,
        3392,
        3477,
        3526,
        3615,
        3675,
        3727,
        3849,
        3906,
        3935,
        4043,
        4049,
        4253,
        4410,
        4445,
        4578,
        4580,
        4821,
        4855,
        4911,
        4934,
        4973,
        5032,
        5099,
        5149,
        5160,
        5411,
        5452,
        5518,
        5526,
        5658,
        5833,
        5855,
        5926,
        5943,
        5957,
        5994,
        6139,
        6185,
        6281,
        6592,
        6622,
        6669,
        6687,
        6697,
        6742,
        6745,
        6778,
        6967,
    )
    basis = {8011 * j + x for j in (0, 1, 4, 6) for x in inner}
    n = 49109
    ds = {x - y for x in basis for y in basis if x > y}
    require(
        len(basis) == 360 and set(range(1, n + 1)) <= ds and n + 1 not in ds,
        "published ruler",
    )
    n_cells = max(basis) + 1
    basis_gap = audit_modes(
        [int(i in basis) for i in range(n_cells)],
        0,
        F(n_cells, n),
        F(n_cells, n),
        F(360**2, n),
    )
    require(
        basis_gap is not None and basis_gap > 0, "five actual-ruler moment inequalities"
    )
    print(
        f"360-mark ruler covers [1,49109], span 55033; five-mode slack > {float(basis_gap):.9f}"
    )
    # Exact pruning test for a nonrestricted ruler, enumerating every branch.
    from collections import defaultdict

    def law(p):
        ans = defaultdict(F)
        for x, a in p.items():
            for y, b in p.items():
                ans[x - y] += a * b
        return ans

    def prune(p, n):
        pair = next(((x, y) for x, y in combinations(p, 2) if abs(x - y) > n), None)
        if pair is None:
            return law(p)
        x, y = pair
        a, b = p[x], p[y]
        total = defaultdict(F)
        for survivor, removed, prob in [(x, y, a / (a + b)), (y, x, b / (a + b))]:
            pp = dict(p)
            pp[survivor] = a + b
            del pp[removed]
            for z, w in prune(pp, n).items():
                total[z] += prob * w
        return total

    marks = (0, 1, 4, 6, 11, 15)
    p = {x: F(1, len(marks)) for x in marks}
    original = law(p)
    after = prune(p, 6)
    for d, w in original.items():
        expected = (
            w
            if 0 < abs(d) <= 6
            else w + sum(v for z, v in original.items() if abs(z) > 6)
            if d == 0
            else 0
        )
        require(after[d] == expected, "pruning identity")
    # Verify the cut-and-copy counting identity on a finite cyclic model.
    period, width = 17, 4
    masses = {0: 2, 1: 5, 6: 1, 8: 7, 14: 3, 16: 4}
    cut = min(
        range(period),
        key=lambda x: sum(masses.get((x + j) % period, 0) for j in range(width)),
    )
    lifted = {(x - cut) % period: w for x, w in masses.items()}
    duplicates = {x + period: w for x, w in lifted.items() if x < width}
    require(
        period * sum(duplicates.values()) <= width * sum(masses.values()),
        "cut strip mass",
    )
    lifted.update(duplicates)
    base_law, lifted_law = law(masses), law(lifted)
    for lag in range(1, width + 1):
        require(
            lifted_law[lag] >= base_law[lag] + base_law[lag - period],
            "cut-and-copy coverage",
        )
    # Independent integer count of the two ways of specifying a rectangle.
    left, right = {0: 1, 1: 1, 4: 1, 6: 1}, {11: 1, 13: 1, 14: 1, 17: 1, 20: 1}
    dl, dr = law(left), law(right)
    cross = defaultdict(int)
    for x in left:
        for y in right:
            cross[x - y] += 1
    require(
        sum(v * dr[h] for h, v in dl.items() if h) != 0, "nonvacuous rectangle check"
    )
    require(
        sum(v * dr[h] for h, v in dl.items() if h)
        == sum(v * (v - 1) for v in cross.values()),
        "rectangle count",
    )
    print("finite rulers, unbounded-span example, and exact clique pruning passed")


if __name__ == "__main__":
    certify_period()
    run_dual()
    check_finite()
