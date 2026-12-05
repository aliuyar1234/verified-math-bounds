"""Linear identities for moments of counts measured in the same graph row."""

from fractions import Fraction as F
from itertools import combinations


def add(m, g, y, t):
    f = g("f")
    z = g("z")
    ph = g("phi")
    O = g("O")
    du = g("dup")
    b = g("b")
    w = g("w")
    mass = {
        "a": g("a"),
        "b": b - du,
        "w": w - O,
        "p": g("S"),
        "r": g("S3"),
        "s": g("S4"),
        "i": g("I"),
        "v": g("bs"),
        "m": ph,
        "e": g("iso"),
        "Y": g("Y"),
    }
    cap = {i: y.hi if i in "abiv" else F(1, 2) if i == "m" else f.hi for i in mass}
    err = {
        "C": g("C"),
        "D": du,
        "O": O,
        "B": g("B"),
        "L": g("loss"),
        "M": g("loss3"),
        "N": g("loss4"),
    }
    moments = {}
    for i in mass:
        for j in (*mass, *err):
            if (j, i) in moments:
                moments[i, j] = moments[j, i]
                continue
            v = m.var(
                "r4_moment_" + i + j,
                0,
                cap[i] * (mass[j].hi if j in mass else err[j].hi),
            )
            moments[i, j] = v
            m.ge(cap[i] * (mass[j] if j in mass else err[j]), v)
            if j in mass:
                m.ge(cap[j] * mass[i], v)

    def moment(vec, j):
        return sum((c * moments[i, j] for i, c in vec.items()), t.cast(0))

    # Each tuple is a nonnegative homogeneous row weight.
    positive = [{i: 1} for i in mass] + [
        {"b": 1, "i": -1},
        {"b": 1, "v": -1},
        {"r": 1, "p": -1},
        {"s": 1, "r": -1},
        {"r": 1, "Y": -1},
    ]
    for vec in positive:
        amt = sum(c * mass[i] for i, c in vec.items())
        prod = {j: moment(vec, j) for j in (*mass, *err)}
        for j in prod:
            m.ge(prod[j], 0)
        for other in positive:
            m.ge(sum(c * prod[j] for j, c in other.items()), 0)
        m.ge(y.hi * amt, prod["a"] + prod["b"])
        m.ge(f.hi * amt, prod["w"] + prod["s"])
        m.ge(f.hi * amt, prod["w"] + prod["e"])
        m.ge(amt / 2, prod["m"])
        for i, k in [("p", "L"), ("r", "M"), ("s", "N")]:
            m.equal(
                prod[i] + prod["C"] + prod[k],
                prod["b"] + prod["w"] + prod["D"] + prod["O"],
            )
        m.ge(prod["s"] + prod["N"], prod["e"])
        # B is only a global budget. Its per-row version here is specifically bad incidences.
        m.ge(z.hi * amt + prod["C"] + prod["B"], prod["i"])
    for i, suf in [
        ("p", ""),
        ("r", "3"),
        ("s", "4"),
        ("v", "block"),
        ("i", "inc"),
        ("m", "mu"),
        ("e", "iso"),
        ("Y", "Y"),
    ]:
        a = moments[i, "a"]
        bb = moments[i, "b"] + moments[i, "D"]
        ww = moments[i, "w"] + moments[i, "O"]
        if suf in ("", "3", "4"):
            for k, val in zip("abw", (a, bb, ww)):
                m.equal(g("P" + k + suf), val)
        elif suf == "block" or suf == "inc":
            for k, val in zip("abw", (a, bb, ww)):
                m.equal(g(("bv" if suf == "block" else "inc_") + k), val)
        elif suf == "mu":
            m.equal(g("mu_a"), a)
            m.equal(g("mu_b"), bb)
            m.equal(g("mu"), a + bb + ww)
        elif suf == "iso":
            m.equal(g("iso_w"), ww)
            m.equal(g("iso_degree"), a + bb + ww)
        else:
            m.equal(g("JY"), a + bb + ww)
    m.equal(g("az"), moments["a", "w"])
    m.equal(g("aw"), moments["a", "w"] + moments["a", "O"])
    m.equal(g("ab"), moments["a", "b"] + moments["a", "D"])
    m.equal(g("alpha"), g("ab") + g("aw") + moments["a", "a"])
    m.equal(g("zw"), moments["w", "w"] + moments["w", "O"])
    m.equal(g("ZC"), moments["w", "C"])
    # Check every square of two row coordinates at fixed rational slopes.
    for i, j in combinations(mass, 2):
        for k in (F(1, 8), F(1, 4), F(1, 2), F(1), F(2), F(4), F(8)):
            m.ge(moments[i, i] + k * k * moments[j, j], 2 * k * moments[i, j])
    # Sharper global budget on bad incidences applies to every bounded multiplier.
    for i in mass:
        m.ge(cap[i] * (g("B") - g("F0") - du), moments[i, "B"])
        m.ge(2 * cap[i] * g("A"), moments[i, "B"])
    return moments
