"""Finite exact dual inequalities for all central lag values and variance branches."""

from r2_refine import F, hat, add, flow, source_kernel
from r2_algebra import require


def prepare(leaf, base, pi, row, spin_floor=F(0)):
    J, L, P = (row[k] for k in ("J", "L", "P"))
    n = leaf["n"]
    require(
        all(type(i) is int and i > 0 for i in (J, L, P))
        and J < n
        and (J + 1) * L - 1 <= P < n * L,
        "refinement domain",
    )
    theta = F(row["theta"])
    require(theta >= 0, "negative diagonal multiplier")
    N, cost, p, pen = source_kernel(leaf, theta, J, L)
    V = 4 / (pi[0] ** 2 * n * n)
    b = F((4 / (pi[1] ** 2 * n**3) * (1 << 60)) // 1, 1 << 60)
    prepared = []
    left = F(0)
    for piece in row["pieces"]:
        lo, hi = F(piece["lo"]), F(piece["hi"])
        require(left == lo < hi <= 1, "central cover")
        left = hi
        u, l = F(piece["u"]), F(piece["l"])
        require(u >= 0 and l >= 0, "negative branch multiplier")
        d = p.copy()
        add(d, hat(0, L), l - u)
        for tag, w in piece["flows"]:
            w = F(w)
            require(w >= 0, "negative flow")
            add(d, flow(tag, P), w)
        den = cost + sum(max(0, z) for z in d.values()) + u * hi - l * lo
        prepared.append((lo, hi, den))
    require(left == 1, "incomplete central cover")
    B = N * base - pen / 4

    def margins(t):
        values = []
        for lo, hi, den in prepared:
            ends = (2 * lo * t, 2 * hi * t + F(2, 3 * n))
            G = max(
                F(0), min(V - b * n + b * n * z - z * z / (3 * n * n) for z in ends)
            )
            values.append(
                B
                + F(leaf["alpha"]) * G / 4
                + spin_floor * (n - F(1, 3) - 2 * n * hi * t)
                - t * den
            )
        return values

    return margins


def threshold(leaf, base, pi, row, spin_floor=F(0)):
    m = prepare(leaf, base, pi, row, spin_floor)
    lo, hi = 38062 * 10**10, 38070 * 10**10
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if min(m(F(mid, 10**15))) > 0:
            lo = mid
        else:
            hi = mid
    return lo
