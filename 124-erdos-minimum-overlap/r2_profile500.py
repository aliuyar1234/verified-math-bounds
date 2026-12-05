"""Exact feasible moment statistics of Haugland's profile in the binding SDP."""

from fractions import Fraction as F
from math import lcm
from r1_stress import haugland


def diagnostic():
    n = 500
    spin = [2 * f - 1 for f in haugland()]
    m = len(spin)
    den = lcm(*(q.denominator for q in spin))
    a = [int(q * den) for q in spin]
    pre = [0]
    for v in a:
        pre.append(pre[-1] + n * v)

    def primitive(t):
        t = max(0, min(m * n, t))
        i, r = divmod(t, n)
        return pre[i] + (a[i] * r if i < m else 0)

    # Coordinates are in 1/m-cell units. Each consecutive offset interval is affine.
    rows = []
    for phase in range(m + 1):
        p = [primitive(m * i - phase) for i in range(n + 2)]
        rows.append([b - a for a, b in zip(p, p[1:])])
    divisor = 3 * m * (m * den) ** 2

    def squares(v):
        return sum(x * x + x * y + y * y for x, y in zip(v, v[1:]))

    tr = F(sum(squares(v) for v in zip(*rows)), divisor)
    wrap = [[z[0] + z[-1]] + z[1:-1] for z in rows]
    q = F(sum(squares(v) for v in zip(*wrap)), n * divisor)
    H = [sum(-2 * (2 * i + 1 - n) * v for i, v in enumerate(z)) for z in rows]
    h = F(sum(x + y for x, y in zip(H, H[1:])), 2 * m * (m * den) * n * n)
    var = F(squares(H), divisor * n**4) - h * h
    s = (n - F(1, 3) - tr) / (2 * n)
    if h != 0 or var > (1 - q) ** 2 / (3 * n * n):
        raise ValueError("infeasible Haugland grid moments")
    return s, q, var


if __name__ == "__main__":
    s, q, var = diagnostic()
    print("Haugland n=500: h=0, S0=", s, "q=", q, "Var(H)=", var)
