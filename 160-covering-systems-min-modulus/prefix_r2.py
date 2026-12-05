"""Directed dyadic evaluation of the support-event independence polynomial."""

from fractions import Fraction
from math import prod

S = 1 << 54


def prefix(k, primes):
    n = 1 << len(primes)
    weights = [Fraction()] + [
        Fraction(1, prod(p - 1 for i, p in enumerate(primes) if mask >> i & 1))
        for mask in range(1, n)
    ]
    for d in range(2, k):
        v, mask = d, 0
        for i, p in enumerate(primes):
            if v % p == 0:
                mask |= 1 << i
                while v % p == 0:
                    v //= p
        if v == 1:
            weights[mask] -= Fraction(1, d)
    assert min(weights) >= 0
    q = [Fraction(1)]
    for mask in range(1, n):
        b = mask & -mask
        rest = mask ^ b
        z = q[rest]
        j = rest
        while True:
            z -= weights[j | b] * q[rest ^ j]
            if j == 0:
                break
            j = (j - 1) & rest
        assert z > 0
        q.append(z)
    union = 1 - q[-1]
    return -((-union.numerator * S) // union.denominator)


if __name__ == "__main__":
    import sys

    print(prefix(int(sys.argv[1]), tuple(map(int, sys.argv[2:]))))
