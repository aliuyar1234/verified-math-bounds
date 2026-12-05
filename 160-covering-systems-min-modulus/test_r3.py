"""Finite CRT and exact Fraction oracles for the R3 comparisons."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import lcm, prod
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
S, A, SS = 2**54, 2**34, 2**40


def hinge(x, d):
    return max(0, x - d) / (1 - d)


def crt_case(moduli):
    period = lcm(*moduli)
    masks = {
        d: [sum(1 << x for x in range(a, period, d)) for a in range(d)] for d in moduli
    }
    full = (1 << period) - 1
    core = period // 3
    fibres = [sum(1 << x for x in range(y, period, core)) for y in range(core)]
    early = []
    for assignment in product(*(masks[d] for d in moduli if d % 3)):
        bits = 0
        for bitmask in assignment:
            bits |= bitmask
        early.append(bits)
    later = [masks[d] for d in moduli if not d % 3]
    covers = 0
    for tail in product(*later):
        union = 0
        for bitmask in tail:
            union |= bitmask
        # F_y is a rational upper on the last charge. Each matching odd
        # congruence contributes 1/3, and the distortion threshold is 1/3.
        raw = [sum((v & f).bit_count() for v in tail) for f in fibres]
        units = [max(0, n - 1) for n in raw]  # 2*F_y
        for old in early:
            cover = (old | union) == full
            if cover:
                covers += 1
                for i, f in enumerate(fibres):
                    assert old & f or units[i] >= 2
            # Integer multiples of t=0, 1/4, 1/2, 3/4. The right-hand
            # side is compared with the actual uniform mass covered.
            for t in (0, 1, 2, 3):
                pos = sum(max(0, 2 * v - t) for v in units)
                deficit = sum(max(0, t - 2 * v) for v in units)
                assert pos == 2 * sum(units) - core * t + deficit
                if cover:
                    assert (4 - t) * old.bit_count() + 3 * pos >= period * (4 - t)
    return covers


def check_transform():
    from test_r2 import bridge

    step = F(1, 6)
    for t in (F(0), F(1, 4), F(2, 3)):
        for a, b in product((F(0), F(1, 6), F(1, 3), F(2, 3), F(1)), repeat=2):

            def value(x, y):
                return hinge(
                    bridge(x, [y, F(1, 3), y], 3, F(1, 3), lambda z: hinge(z, F(1, 4))),
                    t,
                )

            v = value(a, b)
            assert value(a + step, b) >= v and value(a, b + step) >= v
            assert value(a + 2 * step, b) + v >= 2 * value(a + step, b)
            assert value(a, b + 2 * step) + v >= 2 * value(a, b + step)
            assert value(a + step, b + step) + v >= value(a + step, b) + value(
                a, b + step
            )
            lower = max(0, v - step)
            assert (1 - t) * hinge(v, t) <= v + step - t + max(0, t - lower)


def check_crt():
    check_transform()
    a = crt_case((2, 3, 4, 6, 12))
    b = crt_case((2, 3, 4, 6, 12, 24))
    c = crt_case((2, 3, 4, 6, 8, 12, 24))
    assert (a, b, c) == (24, 576, 5424)
    return a, b, c


def two_prime(p, q, h):
    # The old integer is 2^(h-1), so its divisor count is exactly h. There
    # are only finitely many old divisors below K. The q-charge is affine
    # in the new exponent once all exclusions have stabilized.
    k = 13278
    dp, dq = F(34, 100), F(37, 100)
    cp = 1 / (1 - dp)

    def excluded(prime, oldp=0, e=0):
        c = F()
        power = prime
        while power < k:
            bound = (k - 1) // power
            low = [1 << i for i in range(min(h, bound.bit_length()))]
            n = sum(d <= bound for d in low)
            if oldp:
                mult = oldp
                for _ in range(e):
                    if mult > bound:
                        break
                    n += sum(d <= bound // mult for d in low)
                    mult *= oldp
            c += F(n, power)
            power *= prime
        return c

    z = F(h, p - 1) - excluded(p)

    def f(e):
        return hinge(F(h * (e + 1), q - 1) - excluded(q, p, e), dq)

    # Once the hinge is positive the tail has a constant first increment.
    stop = max(8, (int(dq * (q - 1)) + q) // h + 3)
    # For very small h the upper already vanishes, or the answer is
    # extremely small. The full exact tail is still evaluated.
    if z >= dp:
        return F()
    old = f(0)
    b = F()
    power = p
    # Before activation all terms are identically zero. Find the first
    # positive index to avoid arithmetic with huge zero denominators.
    l, r = 0, stop
    while l < r:
        m = (l + r) // 2
        if f(m) > 0:
            r = m
        else:
            l = m + 1
    end = max(8, l + 3)
    for e in range(max(1, l), end + 1):
        nxt = f(e)
        prev = f(e - 1)
        b += (nxt - prev) / p**e
    assert f(end + 1) - f(end) == f(end + 2) - f(end + 1) == F(h, q - 1) / (1 - dq)
    b += (f(end + 1) - f(end)) / (p**end * (p - 1))
    kap = 1 / (1 - min(dp, z))
    return min((cp - kap) * b, cp * max(0, dp - z))


def check_fixtures(binary):
    rows = defaultdict(list)
    for line in subprocess.check_output(
        [binary, "--r3-fixtures"], text=True, cwd=ROOT
    ).splitlines():
        key, *data = line.split()
        rows[key].append(tuple(map(int, data)))
    for h, p, j, d, v in rows["profile"]:

        def amount(theta):
            return max(0, min(h, 2 * h - theta)) / (F(p - 1) * (1 - F(3, 10)))

        ex = amount(F(3, 10) * (p - 1) + F(d * (p - 1), p)) - amount(
            F(3, 10) * (p - 1) + j
        )
        assert v == int(SS * ex)
    for p, q, h, low, value, exit_value in rows["height"]:
        exact = two_prime(p, q, h)
        assert low <= h and 0 <= exit_value <= value and F(value, A) <= exact
    # Check every state projection of every stage by prime-set intersection.
    masks = defaultdict(list)
    for p, r, s, miss, hit in rows["mask"]:
        masks[p].append((tuple(x for x in (r, s) if x), miss, hit))
    following = [()]
    nextq = 503
    for p in sorted(masks, reverse=True):
        records = masks[p]
        assert len({r for r, _, _ in records}) == len(records)
        possible = [r for r in masks if r < p and r <= (13278 - 1) // p]
        assert {frozenset(r) for r, _, _ in records} == {
            frozenset(a) for size in (0, 1, 2) for a in combinations(possible, size)
        }
        for r, miss, hit in records:
            for extended, index in [(r, miss), (r + (p,), hit)]:
                target = tuple(v for v in extended if v <= (13278 - 1) // nextq)
                assert (index == -1 and len(target) > 2) or (
                    index >= 0 and following[index] == target
                )
        following = [r for r, _, _ in records]
        nextq = p
    c = F(50, 33)

    def prob(p, e):
        return 1 - c / p if e == 0 else c * (p - 1) / p ** (e + 1)

    mean = (1 + c / 28) * (1 + c / 30)
    for j, value in rows["block"]:
        exact = sum(
            prod((c / p if x else 1 - c / p) for x, p in zip(xs, (503, 509)))
            for xs in product((0, 1), repeat=2)
            if sum(xs) == j
        )
        assert 0 <= F(value, S) <= exact
    for j, upper in rows["hist"]:
        # The exact dyadic grid event includes no heights below this cut.
        cut = 1
        while cut**32 < 2**j:
            cut += 1
        small = sum(
            (e + 1) * (v + 1) * prob(29, e) * prob(31, v)
            for e in range(cut)
            for v in range(cut)
            if (e + 1) * (v + 1) < cut
        )
        assert F(upper, S) >= mean - small
    for scaled, number in rows["kernel"]:
        p = 29
        delta = F(27, 100)
        cap = 1 / (1 - delta)
        z = F(scaled, 10000)
        kap = 1 / (1 - min(z, delta))
        zero, one, two = (F(A // d, A) for d in (7, 6, 11))

        def kernel(r):
            return (
                (1 - r / p) * zero + r * F(p - 1, p**2) * one + r * F(p - 1, p**3) * two
            )

        val = min(kernel(kap) + (cap - kap) * 2, kernel(cap) + cap * max(0, delta - z))
        assert 0 <= val - F(number, A) < F(5, A)
    for n, number in rows["corepair"]:
        p, q = 7, 13
        z = F()
        past = F()
        increments = []
        for i in range(4):
            for d in range(1, n + 1):
                if n % d == 0:
                    pe = q
                    while d * (p**i) * pe < 13278:
                        pe *= q
                    z += F(q, pe * (q - 1))
            now = hinge(z, F(420, 10000))
            if i:
                increments.append(now - past)
            past = now
        bound = (
            increments[0] / p + increments[1] / p**2 + increments[2] / (p**2 * (p - 1))
        )
        assert 0 <= bound - F(number, S) < F(1, 10**12)
    for h, q, v, number in rows["layer"]:
        j = 13277 // q
        j2 = j // q
        base = F(h, q - 1)
        old = min(base, F(j, q) + F(j2, q * q))
        mixed = F(j // 29, q) + F(j2 // 29, q * q)
        raw = min(
            base - (mixed if v == 1 else 0), (v + 1) * base - old - mixed - F(17, 100)
        )
        expect = max(0, raw) / (1 - F(17, 100))
        assert number == int(A * expect)
    j1 = 145 * 28
    assert rows["layersum"][0][0] == int(
        F(j1, 29) + F(9015, 29**2) + F(12345, 29**2 * 28)
    )
    # Exact first moment with all tails, and finite deficit below saturation.
    caps = {2: F(1), 3: 1 / (1 - F(450, 10000)), 5: 1 / (1 - F(700, 10000))}

    def mass(n):
        prob = F(1)
        for q, c in caps.items():
            e = 0
            while n % q == 0:
                n //= q
                e += 1
            prob *= 1 - c / q if e == 0 else c * (q - 1) / q ** (e + 1)
        return prob if n == 1 else F()

    def div_prob(n):
        v = F(1)
        for q, c in caps.items():
            if n % q == 0:
                v *= c
                while n % q == 0:
                    n //= q
                    v /= q
        return v if n == 1 else F()

    mean = prod(1 + c / (q - 1) for q, c in caps.items()) / 6
    power = 7
    while power < 200:
        mean -= (
            sum(div_prob(n) for n in range(1, 200 // power + 1) if n * power < 200)
            / power
        )
        power *= 7
    delta = F(850, 10000)
    gap = F()
    for n in range(1, 200 // 7 + 1):
        z = F()
        for d in range(1, n + 1):
            if n % d == 0:
                pe = 7
                while d * pe < 200:
                    pe *= 7
                z += F(7, 6 * pe)
        gap += mass(n) * max(0, delta - z)
    exact = (mean - delta + gap) / (1 - delta)
    assert 0 <= F(rows["small"][0][0], S) - exact < F(1, 10**11)
    r2 = list(
        map(
            int,
            subprocess.check_output(
                [binary, "--r2-fixture"], text=True, cwd=ROOT
            ).split(),
        )
    )
    assert rows["census"] == [(r2[0],)]
    for n, h, g, m in rows["chain"]:
        oracle = chain_upper(n, h)
        assert 0 < max(g, m) and max(F(m, A), F(g, A)) <= oracle
    # At zero distortion the exact no-core restricted continuation is the
    # first moment. Compute it by summing the densities of all admissible
    # moduli analytically and compare the native lower floor.
    total = F()
    old = []
    for q in (29, 31, 37, 43):
        mean = prod(1 + F(1, r - 1) for r in old)
        total += mean / (q - 1) if old else F(1, q - 1)
        power = q
        while power < 13278:
            for d in range(1, (13278 - 1) // power + 1):
                z = d
                for r in old:
                    while z % r == 0:
                        z //= r
                if z == 1:
                    total -= F(1, d * power)
            power *= q
        old.append(q)
    assert 0 < F(rows["stop"][0][0], S) <= total


def chain_upper(core, tau):
    # Bound D from the opposite direction: enumerate both potentials using
    # exact fractions. The scalar gets the exact omitted first moment, and
    # both positive kernels of the reduced potential drop the omitted atoms.
    from functools import lru_cache

    primes = (29, 31, 37, 43, 47, 503)

    def atoms(p, rho):
        return [1 - rho / p] + [rho * (p - 1) / p ** (e + 1) for e in range(1, 4)]

    @lru_cache(None)
    def counts(R, j):
        return sum(R % d == 0 for d in range(1, j + 1))

    @lru_cache(None)
    def load(R, h, p):
        j = 13277 // p
        return F(h, p - 1) - F(counts(R, j), p) - F(counts(R, j // p), p * p)

    cap = lambda p: F(25, 24) if p == 503 else F(100, 91)

    def lower(i, R, h):
        p = primes[i]
        z = load(R, h, p)
        c = cap(p)
        delta = 1 - 1 / c
        if i == len(primes) - 1:
            return hinge(z, delta)
        k = 1 / (1 - min(z, delta))
        v = [lower(i + 1, R * p**e, h * (e + 1)) for e in range(4)]
        return max(
            hinge(z, delta) + sum(a * b for a, b in zip(atoms(p, k), v)),
            c * (z - delta) + sum(a * b for a, b in zip(atoms(p, c), v)),
        )

    scalar = F()
    states = [(core, tau, F(1))]
    mean = F(tau)
    for p in primes:
        c = cap(p)
        delta = 1 - 1 / c
        scalar += sum(w * hinge(load(R, h, p), delta) for R, h, w in states)
        scalar += c * (mean - sum(h * w for _, h, w in states)) / (p - 1)
        if p != primes[-1]:
            states = [
                (R * p**e, h * (e + 1), w * v)
                for R, h, w in states
                for e, v in enumerate(atoms(p, c))
            ]
            mean *= 1 + c / (p - 1)
    return scalar - lower(0, core, tau)


if __name__ == "__main__":
    import sys

    if len(sys.argv) == 2:
        print("CRT covers", check_crt())
        check_fixtures(Path(sys.argv[1]).resolve())
    else:
        subprocess.run(
            [sys.executable, "-B", str(ROOT / "verify_r3.py"), "--tests-only"],
            check=True,
            cwd=ROOT,
        )
