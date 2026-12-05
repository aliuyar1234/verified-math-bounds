"""Exact hat refinement and valid rows of the local lag linear program."""

from fractions import Fraction as F


def hat(j, width):
    result = {}
    for i in range(-width + 1, width):
        k = abs(j + i)
        result[k] = result.get(k, F(0)) + F(width - abs(i), width * width)
    return result


def add(out, row, k):
    for j, w in row.items():
        out[j] = out.get(j, F(0)) + k * w


def flow(tag, P):
    typ, *a = tag
    if not all(type(j) is int and j >= 0 for j in a):
        raise ValueError("integer lag required")
    d = {}
    if typ == "triangle" and len(a) == 2 and min(a) > 0:
        j, k = a
        for p, w in [(j, 1), (k, 1), (j + k, -1)]:
            d[p] = d.get(p, 0) + w
    elif typ == "small" and len(a) == 1 and a[0] > 0:
        j = a[0]
        d = {0: 3 * j, j: -1}
    elif typ == "dilate" and len(a) == 3:
        # m S_j^(w) - S_j^(mw) >= 0 by pointwise subadditivity.
        j, w, m = a
        if not (j >= 1 and w >= 1 and m >= 2 and (j + 1) * w * m <= P + 1):
            raise ValueError("dilation domain")
        add(d, hat(j * w, w), m)
        add(d, hat(j * w * m, w * m), -1)
    else:
        raise ValueError("unknown lag flow")
    if not d or max(d) > P:
        raise ValueError("lag range exceeded")
    return d


def source_kernel(leaf, theta, J, L):
    n = leaf["n"]
    mu = list(map(F, leaf["mu"]))
    N = F(0)
    cost = F(0)
    p = {}
    for j in range(1, n + 1):
        a, b = mu[n - j], mu[n + j]
        I = F(1, 2) if j == n else F(1)
        N += I * (max(0, a) + max(0, b))
        if j > J:
            cost += I * (max(0, a) + max(0, b))
            continue
        c = max(0, min(a, b)) + min(0, max(a, b))
        cost += max(0, a - c) + max(0, b - c)
        add(p, hat(j * L, L), 2 * c)
    N += max(0, mu[n])
    add(p, hat(0, L), mu[n] - theta * n / 2)
    penalty = sum(
        max(0, theta - F(w)) * (F(1, 3) if i in (0, n) else 1)
        for i, w in enumerate(leaf["lam"])
    )
    return N, cost, p, penalty
