"""Common-seed, variable-probe estimates with directed integer arithmetic."""

from functools import lru_cache
from fractions import Fraction as F
from maximum_r2 import Maximum, ONE, KUP, lo, hi, mul, mulup, div, divup, dist, sqrtup
import verify_r1 as ref
from arc_majorant_r2 import nonnegative, poly_coeff

RAW = (
    19200858,
    34570967,
    24991406,
    14039671,
    5658440,
    1295223,
    0,
    0,
    114491,
    66977,
    0,
    0,
    20040,
    14854,
    0,
    0,
    8978,
    11109,
    5787,
    1200,
    0,
)


@lru_cache(None)
def extra_kernel():
    w = list(RAW)
    w[0] += 150
    q = tuple(F(x, sum(w)) for x in w)
    nonnegative(poly_coeff(q), F(-1), F(1))
    return q, hi(ref.TH_HI**2 * sum(j * j * v for j, v in enumerate(q)) / 2)


@lru_cache(None)
def cap(c, last):
    q, k = extra_kernel()
    b = 1 - 2 / c
    # Use scalar multiples of the angle reduced by the certified pi bracket.
    # The R1 Taylor sum has a large absolute remainder at high multiples.
    from math import factorial

    h0, h1 = ref.certify_period()
    pi0, pi1 = h0 * ref.TH, h1 * ref.TH_HI

    def sinc(j):
        a, b = j * ref.TH, j * ref.TH_HI
        count = (a + pi0) // (2 * pi1)
        z = a - count * 2 * pi1
        e = (b - count * 2 * pi0) - z
        ref.require(abs(z) < 4 and e >= 0, "reduced angle")
        v = sum((-1) ** i * z ** (2 * i + 1) / factorial(2 * i + 1) for i in range(17))
        s = v + abs(z) ** 35 / factorial(35) + e
        return ref.up(max(s / a, s / b))

    u = [F(1), last * ref.sqrt_up(ref.up(b + 2 * ref.sinc_at_mode(1) / c))]
    u.extend(ref.sqrt_up(b + 2 * sinc(j) / c) for j in range(2, len(q)))
    return hi(sum(z * v for z, v in zip(u, q))), k


class JointMaximum(Maximum):
    def __init__(self, c, factor, r, first, last, pole=F(0), majorants=(), extra=None):
        self.local = () if extra is None else extra
        self.b = 1 - 2 / c
        self.extra_u, self.extra_k = cap(c, last)
        super().__init__(c, factor, r, first, last, pole, majorants)
        self.peak = (
            min(self.u, self.extra_u)
            if mulup(self.extra_k, mulup(self.r, self.r)) <= ONE
            else self.u
        )
        if self.local and all(
            mulup(k, mulup(self.r, self.r)) <= ONE for u, k in self.local
        ):
            self.peak = min(self.peak, max(u for u, k in self.local))

    @lru_cache(maxsize=16384)
    def arc(self, s):
        v = super().arc(s)
        if 2 * s >= lo(F(".398")):
            return v
        U, K = self.extra_u, self.extra_k
        if self.local and s <= lo(F(".15")):
            T = self.moment(s)
            v = min(
                v,
                max(
                    (u + sqrtup(mulup(u, u) + mulup(2 * k, T)) + 1) // 2
                    for u, k in self.local
                ),
            )
        return min(v, (U + sqrtup(mulup(U, U) + mulup(2 * K, self.moment(s))) + 1) // 2)

    def covers(self, pl, ph, xl, xh):
        ph = min(ph, self.peak)
        if pl > ph:
            return True
        r = self.r
        a = div(pl, ONE - xl)
        A = min(self.at, divup(ph, ONE - xh)) if xh < ONE else self.at
        if a > A:
            return True
        v = mulup(mulup(r, r), xh)
        if self.local and a > max(
            divup(u, ONE - mulup(k, v)) if mulup(k, v) < ONE else ONE
            for u, k in self.local
        ):
            return True

        # The Fourier budget at the barycenter is shared by the seed and
        # the surrounding annulus. Each unit outside the seed but inside B_s
        # costs at least 1-k*s^2 in the same budget.
        def local_arc(s):
            upper = self.arc(s)
            kernels = [(self.u, KUP), (self.extra_u, self.extra_k)]
            if self.factor == 2 and s <= lo(F(".15")):
                kernels.extend(self.local)
            for u, k in kernels:
                height = ONE - mulup(k, mulup(s, s))
                if height > 0 and ONE - mulup(k, v) >= height:
                    # a + (u - a*(1-k*v))/height decreases with a
                    # when s^2 >= v. Directed arithmetic keeps that sign.
                    loss = max(0, ONE - mulup(k, v) - height)
                    upper = min(upper, divup(u - mul(a, loss), height))
            return upper

        from copy import copy

        view = copy(self)
        view.arc = self.arc
        view.areas = [(s, k, min(old, local_arc(s))) for s, k, old in self.areas]

        def opposite(rho, win):
            if rho > lo(F(".06")):
                return win
            # Lower bound for Q throughout B_.21(L).
            return min(
                win,
                divup(
                    max(0, self.u - mul(a, max(0, ONE - mulup(KUP, v)))), pole_height()
                ),
            )

        if self.pole:
            rho = sqrtup(mulup(r, r) + v)
            e = div(mul(a, self.r2), mulup(rho, rho))
            win = self.u if mulup(KUP, mulup(rho, rho)) < ONE else ONE
            if e > 0:
                reduced = ONE + divup(opposite(rho, win), e)
                view.pole = divup(mulup(self.pole, reduced), ONE + divup(win, e))
        if Maximum.covers(view, pl, ph, xl, xh):
            return True
        for frac in (100, 85, 110, 70, 120, 95, 90, 105, 130, 80, 150, 60):
            t = r * frac // 100
            t2 = mul(t, t)
            ref.require(mulup(KUP, mulup(t, t)) < ONE, "probe Fourier cap")
            rho = sqrtup(mulup(t, t) + v)
            e = div(mul(a, t2), mulup(rho, rho))
            if e <= 0:
                continue
            h = divup(mulup(self.factor * 4 * self.m, rho), 3 * e)
            test = lo(self.b) + div(mul(4 * (self.m - 1), t), 3 * ONE)
            # Bound the fraction of seed able to meet a point beyond B_r.
            # At any such point, the mean f_t of the seed is at most the
            # following. The gap bound uses splitting by distance from zero.
            tail = ONE
            for j in (1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20):
                g = r * j // 20
                height = max(0, ONE - div(mul(r - g, r - g), mulup(t, t)))
                tail = min(tail, height + divup(v, mul(g, g)))
            # The maximum of P_t when t<=r follows from pointwise ordering.
            # When t>r interpolate with the indicator of the larger ball.
            if t <= r:
                maxi = ph
            else:
                lam = div(self.r2, mulup(t, t))
                cap_t = self.arc(t)
                maxi = min(self.u, mulup(lam, min(ph, cap_t)) + mulup(ONE - lam, cap_t))
            win = (
                min(self.u, self.extra_u)
                if mulup(max(KUP, self.extra_k), mulup(rho, rho)) < ONE
                else ONE
            )
            for mult in (220, 250, 280, 300, 330, 360, 400, 450, 500):
                s = max(r + t, (t * mult) // 100)
                if s <= rho or 2 * (s + t) >= lo(F(".398")):
                    continue
                near = local_arc(s)
                nearbulk = max(0, near - a)
                localbulk = max(0, local_arc(s + t) - a)
                # One seed/exterior orientation is already in integral over
                # the seed. The other only reaches exterior points in B_(r+t).
                cross = mulup(mulup(A, tail), max(0, local_arc(r + t) - a))
                # All bulk/bulk pairs with first coordinate in B_s have both
                # coordinates in B_(s+t), excluding the entire seed.
                core = mulup(A, maxi)
                inside = max(0, localbulk - h)
                rhs = core + cross + mulup(nearbulk, inside) + mulup(h, ONE - a)
                # Beyond B_s use the R2 second convolution bound on the spill.
                eta = sqrtup(mulup(rho, rho) + v)
                e2 = div(mul(a, mul(rho, rho)), mulup(eta, eta))
                low = s - rho
                if self.factor == 1:
                    low = min(low, lo(F(".15")))
                outer = win
                if low > eta and e2 > 0:
                    outer = min(
                        outer,
                        divup(
                            divup(mulup(4 * self.factor * self.m, eta), 3 * ONE)
                            + divup(self.d, dist(low - eta)),
                            e2,
                        ),
                    )
                coef = max(divup(ONE, dist(t)), divup(ONE + divup(outer, e), dist(low)))
                charge = mulup(coef, self.d) + mulup(
                    self.pole, ONE + divup(opposite(rho, win), e)
                )
                if self.factor == 2 and rho <= lo(F(".015")):
                    for pu, pz, pk in self.majorants:
                        J = max(0, pu - mul(a, max(0, pz - mulup(pk, v))))
                        half = (h + 1) // 2
                        rhs = min(
                            rhs,
                            core
                            + cross
                            + mulup(nearbulk, max(0, localbulk - half))
                            + mulup(half, ONE - a + J),
                        )
                if rhs + charge < test:
                    return True
        return False


@lru_cache(None)
def pole_height():
    from math import factorial

    z = ref.TH_HI * F(".21")

    def clow(t):
        return sum((-1) ** j * t ** (2 * j) / factorial(2 * j) for j in range(6))

    v = sum(
        2 * F(w, 1000) * clow((F(5, 2) - j) * z) for j, w in enumerate(ref.WEIGHTS[:3])
    )
    ref.require(v > 0 and F(5, 2) * z < 3, "decreasing cosine amplitude")
    return lo(v * v)
