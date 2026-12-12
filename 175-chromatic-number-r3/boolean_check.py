#!/usr/bin/env python3
"""Stand-alone, integer/rational checker. See R1_REPORT.md for the analytic reduction."""

from collections import defaultdict
from fractions import Fraction as F
from math import isqrt, factorial
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
Q = 10**22
PI = 31415926535897932384626
M = 1 << 18
BOUND = F(14702, 100000)


def check(b, msg):
    if not b:
        raise ValueError(msg)


def check_pi():
    # Machin's identity, alternating series with the first omitted term.
    def atan(n):
        partial = sum(F((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for i in range(24))
        return partial, partial + F(1, 49 * n**49)

    a, b = atan(5)
    c, d = atan(239)
    check(PI < Q * (16 * a - 4 * d) < Q * (16 * b - 4 * c) < PI + 1, "pi")
    check(4**39 * Q < factorial(39), "Taylor remainder")


def sinc(z):
    # z is a nonnegative argument scaled by Q. Error < 10^-10 after
    # accounting for the rounding of the distance and argument (see report).
    if z == 0:
        return Q
    check(z >= Q // 10**6 and z <= 10**5 * Q, "sinc argument")
    x = (z + PI) % (2 * PI) - PI
    u = x * x
    v = s = x
    for i in range(2, 38, 2):
        v = (-v * u) // (Q * Q * i * (i + 1))
        s += v
    return (s * Q) // z


def integers(x):
    return type(x) is int or (type(x) is list and all(map(integers, x)))


def read_witness():
    obj = json.loads((HERE / "witness.json").read_text())
    check(all(map(integers, obj.values())), "integer data")
    scale = obj["scale"]
    den = obj["den"]
    check(type(scale) is int and scale > 0 and den > 0, "scales")
    w = defaultdict(int)
    w[scale**2] = obj["lambda"]
    base = BOUND * den
    check(base.denominator == 1, "bound denominator")
    base = base.numerator
    count = 0
    for weight, v, pairs, points in obj["cuts"]:
        n = len(points)
        check(
            weight >= 0
            and 1 <= n <= 20
            and len(v) == n
            and len(pairs) == n * (n - 1) // 2,
            "cut format",
        )
        check(all(len(p) == 3 for p in points), "dimension")
        # Recursively evaluate the Boolean quadratic on *every* bit vector.
        values = [0]
        for i in range(n):
            line = pairs[i * (i - 1) // 2 : i * (i + 1) // 2]
            for j, c in enumerate(line):
                d2 = sum((a - b) ** 2 for a, b in zip(points[i], points[j]))
                w[d2] -= weight * c
            values += [
                v[i] + value + sum(c for j, c in enumerate(line) if (mask >> j) & 1)
                for mask, value in enumerate(values)
            ]
        check(len(values) == 1 << n and min(values) >= 0, "invalid Boolean inequality")
        count += len(values)
        base -= weight * sum(v)
    base += w.pop(0, 0)
    terms = [(isqrt(d * Q**2) // scale, c) for d, c in w.items() if c]
    check(all(r > 0 for r, c in terms), "tiny distance")
    check(base + sum(c for r, c in terms) >= den, "origin")
    print(
        f"Boolean inequalities: {len(obj['cuts'])}, masks: {count}, distinct frequencies: {len(terms)}",
        flush=True,
    )
    return base, terms


def verify_density():
    check_pi()
    base, terms = read_witness()
    check(base > 0, "constant")
    # Beyond T, each term has modulus <= |c|/(r*T).
    T = sum((abs(c) * Q + r - 1) // r for r, c in terms) // base + 1
    check(0 < T <= 10000 and min(r for r, c in terms) // M > 0, "numerical domain")
    check(max(r for r, c in terms) * T <= 10**5 * Q, "argument bound")
    err = sum(abs(c) for r, c in terms) * (Q // 10**10)
    # |sinc(rt)''| <= r^2/3 and <= 2r/t, the latter by parts.
    b0 = sum(abs(c) * (r + 1) ** 2 for r, c in terms)
    b1 = sum(2 * abs(c) * (r + 1) for r, c in terms)

    def lower(i):
        return base * Q - err + sum(c * sinc((i * r) // M) for r, c in terms)

    stack = [(0, T * M, lower(0), lower(T * M))]
    leaves = 0
    while stack:
        i, j, a, b = stack.pop()
        v = min(a, b)
        check(v > 0, f"nonpositive node {i} or {j}")
        if v * 24 * M * M * Q >= b0 * (j - i) ** 2 or (
            i and v * 8 * i * M >= b1 * (j - i) ** 2
        ):
            leaves += 1
            continue
        k = (i + j) // 2
        check(k > i, "insufficient resolution")
        c = lower(k)
        stack.extend([(i, k, a, c), (k, j, c, b)])
    print(
        f"Radial certificate: {leaves} intervals on [0,{T}], analytic tail to infinity. m1(R^3) <= {BOUND}",
        flush=True,
    )


if __name__ == "__main__":
    verify_density()
