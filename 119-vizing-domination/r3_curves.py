"""Continuous Cauchy--Schwarz constraints represented by sampled tangents in the LP."""

from fractions import Fraction as F


def curves(get, x, y, generations=1):
    # A tuple (n,z,h) stands for n*z >= max(h,0)^2, with n,z nonnegative
    # whenever n>0. The alpha row already separately enforces z>=0.
    for i, (X, Y) in enumerate(((x, y), (y, x))):
        g = lambda n: get(n, i)
        c = lambda a, b: get("cell_" + (a + b if i == 0 else b + a), 0)
        yield X, g("ZC"), g("CP") - X * Y + get("PP", 0) - g("dup") - g("O")
        yield X, g("alpha") - g("ab") - g("aw"), c("a", "a")
        yield X, g("zw"), c("a", "w") - g("O")
        yield g("phi"), g("zw") / 2, g("mu") - g("mu_a") - g("mu_b") - g("O") / 2
        for j in range(7):
            for region in "abw":
                if j == 0 and region != "a":
                    continue
                pref = "bin_" + region + str(j) + "_"
                yield g(pref + "N"), g(pref + "zw"), g(pref + "w") - g(pref + "O")
        for label, base, psize, rep in [
            ("", "alt_", "r", "dup"),
            *((f"gen{j}_", f"gen{j}_next_", "p", "dup") for j in range(generations)),
        ]:
            Z = g(label + "scored_zw")
            O = g(base + "O")
            am = get(label + "scored_cell_" + ("aw" if i == 0 else "wa"), 0)
            yield get(base + psize, 1 - i), Z, am - O
            yield X, Z, get("a", 1 - i) - X * g(base + psize) - g(base + rep) - O


def verify(data, x, y, generations=1):
    get = lambda n, i: data[n, i]
    checked = 0
    for n, z, h in curves(get, x, y, generations):
        assert n >= 0 and n * z >= max(F(0), h) ** 2, (n, z, h)
        checked += 1
    assert checked == 50 + 4 * generations
    return checked
