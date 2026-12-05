"""Exact tests of the suggested multicapacity-only constraints at the old witness."""

from fractions import Fraction as F
from r3_certificates import SLOPES


def verify():
    t, x, A, B, h, phi = map(
        F,
        (
            ".68893494",
            ".0307083908",
            ".0139698330",
            ".0000417445",
            ".0520146190",
            ".4680076452",
        ),
    )
    f = 1 - x
    C = 3 * t - 2 - A - B - h
    a = x * (1 - x) + B - A
    b = x * x + 2 * A - B
    w = t - x - A
    s2 = t - a - C - F(".1213674443")
    s3 = t - a - C
    pa, pb, pw = map(F, (".0022954265", ".0140146888", ".2537091076"))
    P = pa + pb + pw
    assert 0 <= t - a - C - s2 <= F(7, 3) * h and C >= 0
    slacks = []
    for c in (3, 4):
        assert s3 <= c * f * phi and pa + pb <= x * s3 and 2 * pw + pb <= f * (s3 + C)
        assert 2 * P <= s3 + pa + f * C
        for K, ck in SLOPES:
            target = K * (f - x / 2 - ck * phi)
            slack = c * f * (w + b) + (K - 1 - c) * pw + (K - c) * pb - target * s3
            slacks.append(slack)
            assert slack >= 0
            assert (
                K * (1 - x / 2 - ck * phi) * s3
                <= c * f * t + (K - 1 - c) * P + c * b + c * f * C
            )
    for i, si in ((2, s2), (3, s3), (4, s3)):
        for j, sj in ((2, s2), (3, s3), (4, s3)):
            assert si * sj <= (i + j) * f * P
    lower = (2 - x) * phi - phi**2
    assert lower > t
    print(
        "R2 point, capacities 3 and 4: full recovery and all tested raw row/rectangle inequalities pass"
    )
    print("R2 point, capacity-3 mass and smallest W-row slack:", s3, min(slacks))
    print("disjoint-direction lower bound at its factor parameters:", lower)
    print("exact violation:", lower - t)


if __name__ == "__main__":
    verify()
