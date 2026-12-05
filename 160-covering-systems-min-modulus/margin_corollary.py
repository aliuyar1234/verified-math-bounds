"""Exact sensitivity of the displayed Dai–Li–Li–Yi Section 6.1 witness."""

from fractions import Fraction as F


def prime_factors(number):
    p = 2
    while p * p <= number:
        if number % p == 0:
            yield p
            while number % p == 0:
                number //= p
        p += 1
    if number > 1:
        yield number


def main():
    # Formula (58), with the exact upper and lower endpoints printed in Section 6.1.
    total = F(
        183094911650617622458764685359451238903,
        1764570451786702440402513892265164800000,
    )
    total += F(2406579864600762 - 5740271089542, 2**50)
    total -= F(1230344533175833263 + 8837268985393504, 10**18)
    assert total < F(997, 1000)
    deltas = dict(
        zip(
            (29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73),
            (
                30000,
                40000,
                36929,
                55562,
                74789,
                72667,
                99077,
                106093,
                118857,
                124385,
                131391,
                141938,
            ),
            strict=True,
        )
    )
    for d in range(13999, 1, -1):
        mass = F(1, d)
        for p in prime_factors(d):
            if p in deltas:
                mass *= F(10**6, 10**6 - deltas[p])
            elif p > 23:
                mass *= 2
        if total + mass >= 1:
            print("Source-dependent upper bound on the minimum modulus", d)
            print("Certified residual margin", 1 - total)
            print("First additional charge to exceed the budget", mass)
            assert d == 13977 and 0 < 1 - total <= mass
            return
        total += mass
    raise AssertionError("missing stopping point")


if __name__ == "__main__":
    main()
