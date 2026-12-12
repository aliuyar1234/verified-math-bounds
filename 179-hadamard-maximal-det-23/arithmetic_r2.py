"""Extra arithmetic and symmetry checks for equal seven-part Grams.

The general implications in the report are algebraic. The finite computations
here check identities, examples, the explicit congruences, and order 511.
"""

from math import isqrt, prod
from stability_r2 import hilbert, primes_of


def valuations(n):
    for p in primes_of(n):
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        yield p, exponent
    assert n == 1


def normtest(z, D):
    assert D in (3, 7)
    excluded = {2} if D == 3 else {3, 5, 6}
    return all(not (e % 2 and p % D in excluded) for p, e in valuations(z))


def representation(z, D):
    # 4z = u^2 + Dv^2, so u and v have the same parity.
    for y in range(isqrt(4 * z // D) + 1):
        m = 4 * z - D * y * y
        x = isqrt(m)
        if x * x == m:
            assert (x - y) % 2 == 0 and ((x - y) // 2) ** 2 + (x - y) // 2 * y + (
                (D + 1) // 4
            ) * y * y == z
            return x, y
    return None


def quotient(q, b, x, y):
    # Paley skew matrix of order seven.
    if (b - x) % 7:
        x = -x
    assert (b - x) % 7 == 0
    z = (b - x) // 7
    return [
        [z + (x if i == j else y if (i - j) % 7 in {1, 2, 4} else -y) for j in range(7)]
        for i in range(7)
    ]


def check_quotient(q, b, M):
    for A in [M, list(zip(*M))]:
        assert all(sum(row) == b and all(x % 2 and abs(x) < q for x in row) for row in A)
        for i, x in enumerate(A):
            for j, y in enumerate(A):
                assert sum(r * s for r, s in zip(x, y)) == (11 * q - 3) * (i == j) - q


def check_arithmetic():
    assert 73 * 7 == 511 and 508 == 4 * 127 and 800 == 11 * 73 - 3
    assert pow(127, 18, 73) == 72 and all(127 % p for p in range(2, 12))
    assert all(73 % p for p in range(2, 9))
    primes = [p for p in range(11, 74) if all(p % q for q in range(2, isqrt(p) + 1))]
    assert [p for p in primes if 7 * (73 // p) * (p + 1) >= 508] == [73]
    assert 6 * 74 < 508 <= 7 * 74
    check_quotient(73, 17, quotient(73, 17, 10, 10))
    assert 127 == 7**2 + 7 * 6 + 6**2
    assert 200 == 10**2 + 10 * 5 + 2 * 5**2
    # If t is 2 mod 73*127^2, q is divisible by 73 and 127 occurs
    # exactly once in (7q-3)/4.
    assert (16 * 2**2 + 4 * 2 + 1) % 73 == 0 and (28 * 2**2 + 7 * 2 + 1) % 127**2 == 127
    assert all(4 + z < 16 for z in (3, 7))
    assert 21 == 3**2 + 3 * 2**2
    tests = 0
    survivors = []
    for t in range(-300, 301):
        if not t:
            continue
        b = 8 * t + 1
        q = 16 * t * t + 4 * t + 1
        a, d = 7 * q - 3, 11 * q - 3
        assert b * b == 4 * q - 3 and 4 * a == 7 * b * b + 9 and 4 * d == 11 * b * b + 21
        assert 21 * q == 9 + 3 * a and a + 4 * q == d and d - 7 * q == b * b
        assert a % 4 == d % 4 == 0
        assert 21 * q == 3 * (a + 3)
        # Work with a union of small factorizations, not their product.
        ps = {2, 3, 7} | set(primes_of(a)) | set(primes_of(q)) | set(primes_of(d))
        eps1 = {p: hilbert(a, q, p) for p in ps}
        eps2 = {p: hilbert(d, -7, p) for p in ps}
        both = {p: hilbert(-a, d, p) for p in ps}
        assert prod(eps1.values()) == prod(eps2.values()) == 1
        assert all(eps1[p] == hilbert(a, -3, p) and eps1[p] * eps2[p] == both[p] for p in ps)
        assert all(p == 3 or eps1[p] == 1 or eps2[p] == 1 for p in ps)
        rep1, rep2 = representation(a // 4, 3), representation(d // 4, 7)
        assert (rep1 is not None) == normtest(a // 4, 3) == (min(eps1.values()) == 1)
        assert (rep2 is not None) == normtest(d // 4, 7) == (min(eps2.values()) == 1)
        assert (min(both.values()) == 1) == bool(rep1 and rep2)
        if rep1 and rep2:
            survivors.append(7 * q)
            assert t % 3 != 1 and t % 7 != 6 and t % 4 != 3
            check_quotient(q, b, quotient(q, b, *rep2))
        tests += 1
    assert min(survivors) == 511
    print(
        "EQUAL BLOCKS: Hilbert and norm checks",
        tests,
        "passes",
        len(survivors),
        "first orders",
        sorted(survivors)[:10],
    )
    print("ORDER 511: no prime above 7 divides a signed stabilizer")


if __name__ == "__main__":
    check_arithmetic()
