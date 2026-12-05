"""Directed fixed-point certificate at a maximum of a parabolic convolution."""

from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
import verify_r1 as ref

Q = ref.Q
K = ref.KAPPA

SCALE = 10**14


def lo(x):
    return (x.numerator * SCALE) // x.denominator


def hi(x):
    return -((-x.numerator * SCALE) // x.denominator)


def mul(a, b):
    return a * b // SCALE


def mulup(a, b):
    return -((-a * b) // SCALE)


def div(a, b):
    return a * SCALE // b


def divup(a, b):
    return -((-a * SCALE) // b)


def sqrtup(a):
    return isqrt(a * SCALE) + 1


ONE = SCALE
KUP = hi(K)
THLO = lo(ref.TH)
L4 = lo(ref.TH**4 * sum(q * j**4 for j, q in enumerate(Q)) / 24)
L4HI = hi(ref.TH_HI**4 * sum(q * j**4 for j, q in enumerate(Q)) / 24)
L6 = hi(ref.TH_HI**6 * sum(q * j**6 for j, q in enumerate(Q)) / 720)


@lru_cache(maxsize=131072)
def dist(x):
    ref.require(0 < x <= lo(F(".399")), "positive short lag")
    z = mul(THLO, x)
    v = mul(z, z)
    vhi = mulup(z, z)
    return (
        v // 2
        - divup(mulup(vhi, vhi), 24 * ONE)
        + mul(mul(v, v), v) // 720
        - divup(mulup(mulup(vhi, vhi), mulup(vhi, vhi)), 40320 * ONE)
    )


class Maximum:
    def __init__(self, c, factor, r, first, last, pole=F(0), majorants=()):
        ref.require(factor in (1, 2) and (factor == 1 or pole == 0), "period choice")
        ref.require(0 <= first < last <= 1 and pole >= 0, "branch endpoints")
        m = 1 / c
        residual = 1 - 2 * m
        total = ref.up(residual + 2 * m * ref.sinc_at_mode(1))
        mode_one = last * ref.sqrt_up(total)
        coeff = [F(1), mode_one] + [
            ref.sqrt_up(residual + 2 * m * ref.sinc_at_mode(j))
            for j in range(2, len(Q))
        ]
        self.d = hi(total * (1 - first**2))
        self.u = hi(sum(q * z for q, z in zip(Q, coeff)))
        self.m = hi(m)
        self.r = lo(r)
        ref.require(F(self.r, SCALE) == r, "exact fixed-point radius")
        self.pole = hi(pole)
        self.factor = factor
        self.target = lo(residual + 4 * m * r / 3)
        self.r2 = mul(self.r, self.r)
        ref.require(
            mulup(KUP, mulup(self.r, self.r)) < ONE, "parabola has a Fourier majorant"
        )
        ref.require(
            mulup(2 * KUP, mulup(self.r, self.r)) < ONE // 2,
            "positive linear seed-variance deduction",
        )
        self.initial = self.target - divup(self.d, dist(self.r)) - self.pole
        ref.require(0 < self.initial < self.u, "nonempty positive peak range")
        self.majorants = majorants
        self.variance = self.moment(self.r)
        self.at = self.arc(self.r)
        self.areas = []
        for percent in (
            210,
            200,
            215,
            205,
            220,
            195,
            225,
            190,
            185,
            180,
            175,
            170,
            165,
            160,
            150,
            140,
            130,
            120,
            110,
            230,
            235,
            240,
        ):
            s = self.r * percent // 100
            if s >= lo(F(".089")):
                continue
            R = 2 * s
            R2 = mul(R, R)
            R2hi = mulup(R, R)
            k4 = L4 - mulup(L6, R2hi)
            if k4 < 0 or mulup(L4HI, mulup(R2hi, R2hi)) >= ONE:
                continue
            gamma = min(
                div(ONE, mulup(self.r, self.r)) - KUP,
                div(ONE, R2hi) - KUP + mul(k4, R2),
            )
            slope = div(mul(2 * self.u, gamma), KUP)
            if slope > self.u:
                self.areas.append((s, slope, self.arc(s)))
        ref.require(bool(self.areas), "available shells")

    @lru_cache(maxsize=16384)
    def moment(self, x):
        ref.require(0 < 2 * x < lo(F(".398")), "single-baseline local variance")
        R = 2 * x
        return divup(mulup(16 * self.m, mulup(mulup(x, x), x)), 3 * ONE) + divup(
            mulup(mulup(R, R), self.d), dist(R)
        )

    @lru_cache(maxsize=16384)
    def arc(self, x):
        if 2 * x >= lo(F(".398")):
            return ONE
        return min(
            ONE,
            (
                self.u
                + sqrtup(mulup(self.u, self.u) + mulup(2 * KUP, self.moment(x)))
                + 1
            )
            // 2,
        )

    def covers(self, pl, ph, xl, xh):
        R, r2, u, D = self.r, self.r2, self.u, self.d
        if pl > ph or xl > xh:
            return True
        a = div(pl, ONE - xl)
        if a > self.at:
            return True
        v = mulup(mulup(R, R), xh)
        rho = sqrtup(mulup(R, R) + v)
        eta = sqrtup(mulup(rho, rho) + v)
        e = div(mul(a, r2), mulup(rho, rho))
        e2 = div(mul(a, mul(rho, rho)), mulup(eta, eta))
        if min(e, e2) <= 0:
            return False

        def credit_at(x):
            # Concave truncated second-moment estimate.
            return (
                2 * x
                - 4 * mulup(x, sqrtup(x))
                - mulup(x, x)
                - mulup(2 * KUP, mulup(mulup(R, R), x))
            )

        spread = max(
            mul(xl, ONE // 2 - mulup(2 * KUP, mulup(R, R))),
            min(credit_at(xl), credit_at(xh)),
            0,
        )
        discount = max(0, mul(mul(a, a), spread) - mulup(u - ph, self.at))
        h = divup(mulup(4 * self.factor * self.m, rho), 3 * e)
        base = min(h, ph)
        win = u if mulup(KUP, mulup(rho, rho)) < ONE else ONE
        arc_rho = self.arc(rho)

        def far(z):
            if z <= eta:
                return win
            return min(
                win,
                divup(
                    divup(mulup(4 * self.factor * self.m, eta), 3 * ONE)
                    + divup(D, dist(z - eta)),
                    e2,
                ),
            )

        for s, slope, near in self.areas:
            if s <= rho:
                continue
            coeff = divup(ONE, dist(R))
            # Points with |y|<s-rho give no outer charge. Beyond 2s only
            # distance from a lattice point matters. The antipodal ball is
            # paid separately on the doubled period.
            tail_distance = min(2 * s, lo(F(".15"))) if self.factor == 1 else 2 * s
            coeff = max(
                coeff, divup(ONE + divup(far(tail_distance), e), dist(tail_distance))
            )
            for j in range(12):
                if j < 6:
                    left = s - rho + rho * j // 6
                    right = s - rho + (rho * (j + 1) + 5) // 6
                else:
                    left = s + s * (j - 6) // 6
                    right = s + (s * (j - 5) + 5) // 6
                gap = max(0, s - right)
                height = ONE - div(mul(gap, gap), mulup(rho, rho))
                cap = min(
                    far(left),
                    mulup(height, min(arc_rho, max(0, self.arc(right + rho) - a))),
                )
                spill = divup(cap, e)
                q = min(
                    divup(min(ONE, divup(mulup(right, right), r2)) + spill, dist(left)),
                    divup(ONE, dist(R)) + divup(spill, dist(left)),
                )
                coeff = max(coeff, q)
            charge = mulup(D, coeff) + mulup(self.pole, ONE + divup(win, e))
            cross = divup(mulup(slope, u) + discount, slope + ph - u)
            near = min(near, cross)
            rhs = base + mulup(ph - base, near) + charge - discount
            for poly_upper, poly_at_zero, poly_curve in self.majorants:
                if self.factor != 2 or rho > lo(F(".015")):
                    continue
                jcap = max(
                    0, poly_upper - mul(a, max(0, poly_at_zero - mulup(poly_curve, v)))
                )
                half = (h + 1) // 2
                if half <= ph:
                    rhs = min(
                        rhs,
                        half
                        + mulup(ph - half, near)
                        + mulup(half, jcap)
                        + charge
                        - discount,
                    )
            if rhs < self.target:
                return True
        return False

    def prove(self):
        count = 0

        def rec(pl, ph, xl, xh, depth):
            nonlocal count
            if pl > self.u or ph < self.initial:
                return
            ph = min(ph, self.u)
            pl = max(pl, self.initial)
            xh = min(
                xh,
                ONE - div(pl, self.at),
                divup(self.variance, mul(2 * mul(pl, pl), self.r2)),
            )
            if xh < xl:
                return
            count += 1
            if self.covers(pl, ph, xl, xh):
                return
            ref.require(depth < 34, "unresolved soft maximum " + str((pl, ph, xl, xh)))
            if (ph - pl) * 3 > xh - xl:
                p = (pl + ph) // 2
                rec(pl, p, xl, xh, depth + 1)
                rec(p, ph, xl, xh, depth + 1)
            else:
                x = (xl + xh) // 2
                rec(pl, ph, xl, x, depth + 1)
                rec(pl, ph, x, xh, depth + 1)

        rec(self.initial, self.u, 0, ONE, 0)
        return count
