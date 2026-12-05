"""A rational lower bound on BBMST's optimized *majorant*, not on covered mass."""

from fractions import Fraction as F
from math import gcd, isqrt


def prime_list(limit):
    s = bytearray(b"\1") * (limit + 1)
    s[:2] = b"\0\0"
    for i in range(2, isqrt(limit) + 1):
        if s[i]:
            s[i * i :: i] = b"\0" * ((limit - i * i) // i + 1)
    return [i for i in range(limit + 1) if s[i]]


def floor_bound(K, limit=2000):
    scale = 10**14
    primes = prime_list(limit)
    G = H = scale
    total = 0
    # G,H are lower bounds on E tau and E tau^2; gup brackets E tau from above.
    gup = scale
    for p in primes:
        if p >= 29:
            excluded = {}
            power = p
            while power < K:
                for m in range(1, (K - 1) // power + 1):
                    t = m
                    ratio = F(1)
                    for q in primes:
                        if q >= p or q > t:
                            break
                        e = 0
                        while t % q == 0:
                            t //= q
                            e += 1
                        if e:
                            ratio *= 1 + F(e * (q - 1), q)
                    if t == 1:
                        weight = excluded.get(m, (F(0), ratio))[0] + F(1, power)
                        excluded[m] = (weight, ratio)
                power *= p
            ex = sum((v[0] / m for m, v in excluded.items()), F(0))
            one = F(G, scale * (p - 1)) - ex
            corr = sum((v[0] * v[1] / m for m, v in excluded.items()), F(0))
            two = F(H, scale * (p - 1) ** 2) - F(2 * gup, scale * (p - 1)) * corr
            # Round the positive double sum down termwise, exploiting symmetry.
            entries = list(excluded.items())
            cross = 0
            for i, (m, (u, _)) in enumerate(entries):
                for j in range(i + 1):
                    n, (v, _) = entries[j]
                    d = m * n // gcd(m, n)
                    cross += (
                        scale
                        * (1 + (i != j))
                        * u.numerator
                        * v.numerator
                        // (d * u.denominator * v.denominator)
                    )
            two += F(cross, scale)
            term = max(F(0), min(one, two))
            total += scale * term.numerator // term.denominator
        G = G * p // (p - 1)
        gup = (gup * p + p - 2) // (p - 1)
        H = H * ((p - 1) ** 2 + 3 * p - 1) // (p - 1) ** 2
    return total, scale


if __name__ == "__main__":
    import sys

    k = int(sys.argv[1]) if len(sys.argv) > 1 else 13278
    print(k, *floor_bound(k))
