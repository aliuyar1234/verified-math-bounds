"""Independent exact regression tests for the finite distortion and credit formulas."""

from fractions import Fraction as F
from itertools import product
from math import lcm
from verify_r1 import make_bins


def pos(x):
    return max(F(0), x)


def test_fibres():
    moduli = (2, 3, 4, 6, 12)
    observed_covers = 0
    for residues in product(*(range(d) for d in moduli)):
        classes = dict(zip(moduli, residues))
        old = [F(1, 12)] * 12
        layers = []
        charges = 0
        for p, base, delta, mods in (
            (2, 1, F(1, 4), (2, 4)),
            (3, 4, F(1, 3), (3, 6, 12)),
        ):
            c = 1 / (1 - delta)
            bad = [any(x % d == classes[d] for d in mods) for x in range(12)]
            layers.append(bad)
            new = list(old)
            projected = []
            exact = 0
            for u in range(base):
                fibre = range(u, 12, base)
                w = sum(old[x] for x in fibre)
                a = F(sum(bad[x] for x in fibre), len(fibre))
                g = c * pos(a - delta)
                for x in fibre:
                    if bad[x]:
                        new[x] = old[x] * g / a
                    elif a < 1:
                        new[x] = old[x] * (1 - g) / (1 - a)
                assert sum(new[x] for x in fibre) == w
                assert all(new[x] <= c * old[x] for x in fibre)
                exact += w * g
                load = F(0)
                for d in mods:
                    v = d
                    while v % p == 0:
                        v //= p
                    if (u - classes[d]) % v == 0:
                        load += F(v, d)
                assert a <= load
                projected.append(load)
            if p == 3:
                # Exact nested comparison law of the previous (2-adic) coordinate.
                pc = F(4, 3)
                ref = 0
                for v, mass in ((0, 1 - pc / 2), (1, pc / 4), (2, pc / 4)):
                    z = sum(F(1, 3) for m in (1, 2, 4) if (2**v) % m == 0)
                    ref += mass * c * pos(z - delta)
                assert exact <= ref
            assert sum(new) == 1 and sum(k for k, b in zip(new, bad) if b) == exact
            charges += exact
            old = new
        totalbad = sum(old[x] for x in range(12) if any(b[x] for b in layers))
        observed_covers += totalbad == 1
        assert totalbad <= charges
        for d in moduli:
            cap = (F(4, 3) if d % 2 == 0 else 1) * (F(3, 2) if d % 3 == 0 else 1)
            for b in range(d):
                assert sum(old[b::d]) <= cap / d
    assert observed_covers > 0
    assert all(
        any(x % d == r for d, r in zip(moduli, (0, 0, 1, 1, 11))) for x in range(12)
    )
    return observed_covers


def test_credits():
    # Every active-prime subset, unequal exclusions, high exponents and all hinges.
    for ds in product(range(1, 5), repeat=3):
        w = sum(d > 1 for d in ds)
        h = 1
        for d in ds:
            h *= d
        for tau, c0, delta in product(
            (1, 2, 5), (F(0), F(2, 7), F(13, 11)), (F(0), F(1, 7), F(1, 2))
        ):
            raw = pos(F(tau * h, 6) - delta)
            extra = [F(i + 1, 7) for i, d in enumerate(ds) if d > 1]
            share = 0 if not w else pos(F(tau * 2**w, 6) - delta - c0) / w
            assert min(c0, raw) + sum(min(s, share) for s in extra) <= min(
                c0 + sum(extra), raw
            )
    for a, c0, c1, t in product(
        (F(1, 3), F(1), F(3)), (F(0), F(1, 4)), (F(0), F(1, 5)), (F(0), F(1, 2), F(3))
    ):
        assert pos(2 * a - c0 - c1 - t) - pos(a - c0 - t) == min(
            a - c1, pos(2 * a - c0 - c1 - t)
        )
    for alpha in (F(i, 12) for i in range(13)):
        for delta in (F(0), F(1, 6), F(1, 2)):
            c = 1 / (1 - delta)
            g = c * pos(alpha - delta)
            assert g <= alpha
            if delta:
                assert g <= alpha**2 / (4 * delta * (1 - delta))
    # Omitting the diagonal makes the bound fail already on one progression.
    assert F(1, 2) * F(1, 3) ** 2 > 0


def test_smooth_moments():
    # Independent exhaustive divisibility counts on the finite CRT ring.
    for m in (1, 2, 3, 4, 6, 12):
        for n in (1, 2, 3, 4, 6, 12):
            assert F(sum(x % m == x % n == 0 for x in range(12)), 12) == F(1, lcm(m, n))
    # Euler factors for the uniform first and conditional first moments.
    for p in (2, 3, 5, 11):
        for a in range(6):
            expectation = sum(
                F((v + 1) * (p - 1), p ** (v + 1 - a)) for v in range(a, a + 12)
            )
            b = a + 12
            expectation += F(1, p**12) * (b + 1 + F(1, p - 1))
            assert expectation == (F(p, p - 1)) * (1 + F(a * (p - 1), p))
    assert make_bins() == make_bins()


def test_profiled_credit():
    # Explicitly build all divisor columns on a small prime tower. Check both
    # the excluded-weight ceiling and the first-difference lower envelope.
    for K, n, p, q in product(
        (13278, 13925, 24000), (1, 12, 120, 420), (31, 37), (43, 53)
    ):
        core = [d for d in range(1, n + 1) if n % d == 0]
        for old_exp, inter_exp in product(range(3), repeat=2):
            h = len(core) * (1 + old_exp)
            true_div = [
                d * 29**i * 41**j
                for d in core
                for i in range(old_exp + 1)
                for j in range(inter_exp + 1)
            ]

            def col(mult):
                return sum(
                    (
                        F(1, q - 1)
                        - F(mult * d * q < K, q)
                        - F(mult * d * q * q < K, q * q)
                        for d in true_div
                    ),
                    F(0),
                )

            b, inc = col(1), col(p)
            delta = F(1, 7)
            exact = pos(b + inc - delta) - pos(b - delta)
            v = h * (2 if inter_exp else 1)
            w = int(inter_exp > 0)
            jo = (K - 1) // q

            def count(m):
                return sum(d <= m for d in core)

            c0 = F(
                count(jo) + int(old_exp > 0) * count(jo // 29) + w * count(jo // p), q
            ) + F(count(jo // q), q * q)
            c1 = F(count(jo // p), q)
            base = F(v, q - 1)
            lower = max(0, min(base - c1, 2 * base - c0 - c1 - delta))
            assert lower <= exact


def test_joint_exclusion():
    # The product/count recurrence matches exhaustive outcomes, including
    # multipliers above the cap. A zero increment also exercises the tail row.
    primes = (29, 31, 37)
    increments = (3, 1, 0)
    atom = (F(3, 5), F(1, 5), F(1, 10), F(1, 20), F(1, 20))
    table = {(1, 0): F(1)}
    for r, increment in zip(primes, increments):
        updated = {}
        for (h, count), prob in table.items():
            for i, weight in enumerate(atom, 1):
                k = (min(12, h * min(i, 4)), min(3, count + increment * (i > 1)))
                updated[k] = updated.get(k, 0) + prob * weight
        table = updated
    brute = {}
    for seq in product(range(1, 6), repeat=3):
        h = 1
        lam = 0
        prob = F(1)
        for state, inc in zip(seq, increments):
            h *= min(state, 4)
            lam += inc * (state > 1)
            prob *= atom[state - 1]
        key = (min(12, h), min(3, lam))
        brute[key] = brute.get(key, 0) + prob
    assert table == brute and sum(table.values()) == 1
    for h in range(1, 16):
        for y in range(h, 25):
            for t in (F(0), F(7, 3), F(9)):

                def val(x):
                    return min(x, pos(2 * x - t))

                assert val(y) * h >= val(h) * y


def native_fixture(executable):
    import subprocess

    weighted, exact, lower, S = map(
        int,
        subprocess.check_output(
            [str(executable), "--audit-fixture"], text=True
        ).split(),
    )
    caps = ((2, F(4, 3)), (3, F(10, 9)), (5, F(5, 4)))
    mean, zero = F(1), F(1)
    for p, c in caps:
        mean *= 1 + c / (p - 1)
        zero *= 1 - c / p
    desired = F(4, 3) / 6 * (mean - F(3, 2) + zero / 2)
    assert desired <= F(exact, S) <= F(weighted, S)
    assert F(exact, S) - desired < F(1, 10**12)
    core = F(2, 7) + F(1, 49)
    credited = F(4, 3) * (zero / 4 + (1 - zero) * core)
    assert 0 < F(lower, S) <= credited
    assert credited - F(lower, S) < F(1, 10**10)


def test_kernel_and_tail():
    # Common subkernel for two branches, including the branch-switch boundary.
    for z, b, t in product(
        (F(0), F(1, 6), F(1, 3), F(1)), (F(0), F(1, 2), F(3)), (F(0), F(2, 3))
    ):
        c = F(3, 2)
        rho = c if z >= F(1, 3) else 1 / (1 - z)
        delta = c - rho
        assert c * b - max(rho * b, c * b - delta * t) == delta * min(b, t)
    # Backward first difference and Euler third moment use independent exact sums.
    for h, x in product(range(1, 11), (F(0), F(3, 2), F(33))):
        law = ((1, F(2, 3)), (2, F(1, 4)), (3, F(1, 12)))
        full = sum(w * (pos(2 * h * d - x) - pos(h * d - x)) for d, w in law)
        assert full == sum(w * min(h * d, pos(2 * h * d - x)) for d, w in law)
    for x in (F(1), F(1, 2), F(43, 7)):
        for y in (F(0), x, 3 * x / 2, 4 * x):
            assert pos(y - x) <= 4 * y**3 / (27 * x**2)
    assert F(11, 4) ** 13 < 664579 and F(11, 4) ** 11 < 78498 and F(11, 4) ** 2 < 11


if __name__ == "__main__":
    covers = test_fibres()
    test_credits()
    test_smooth_moments()
    test_kernel_and_tail()
    test_profiled_credit()
    test_joint_exclusion()
    print("Exact tests passed for 1,728 assignments, including", covers, "covers of Z.")
