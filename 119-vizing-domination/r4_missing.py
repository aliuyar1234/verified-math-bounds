"""Price the actual missed set, including its half-capped packing and its size."""

from collections import defaultdict
from fractions import Fraction as F
from r2_certificates import Expr
from r3_certificates import SLOPES
from r4_select import index


def add(m, bins):
    ix = defaultdict(list)
    for i, n in enumerate(m.names):
        ix[n].append(i)

    def val(i):
        return Expr(m, {i: F(1)}, *m.bounds[i])

    def at(n, s):
        return val(index(ix, n, s))

    for side in (0, 1):
        p = at("x" if side else "y", 0)
        g = lambda n: at(n, side)
        r = lambda n: at(n, 1 - side)
        f = g("f")
        Wpack = r("rhoW")
        ph, phW = r("phi"), r("phiW")

        def cuts(R, cost, cover, pack, credit, mass, conditional=False):
            m.ge(R + cost, cover * mass)
            if conditional:
                m.ge(R, 2 * credit)
            for K, c in SLOPES:
                m.ge(R * (1 + K * c / 2) + K * cost, K * (cover - pack / 2) * mass)
                if conditional:
                    m.ge(R + K * cost + K * (1 + c) * credit, K * cover * mass)
                m.ge(R * (1 + K / 2) + K * cost + K * c * credit, K * cover * mass)

        groups = [f"bin_{cl}{j}_" for cl in "abw" for j in range(bins + 1)]
        for idx, st in enumerate(groups):
            h = lambda n: g(st + n)
            v = lambda n: g("r4_" + st + n)
            I = h("inc")
            core = h("b") + h("w") - h("C") - h("loss")
            weights = [
                ("core", core, [v("P" + k) for k in "abw"]),
                ("inc", I, [h("inc" + k) for k in "abw"]),
                ("mu", h("phi"), [h("mu" + k) for k in "abw"]),
            ] + [(k, v(k), [v(k + j) for j in "abw"]) for k in ("e", "Y", "v")]
            for tag, mass, mom in weights:
                cuts(v(tag + "full"), sum(mom), 1, p, v(tag + "fullcredit"), mass)
                cuts(
                    v(tag + ("Wmiss" if tag in ("e", "Y", "v") else "w")),
                    sum(mom[1:]),
                    f,
                    Wpack,
                    v(tag + "wcredit"),
                    mass,
                    True,
                )
            pos = side * len(groups) + idx
            high = val(ix["r4_excess_mass"][pos])
            low = I - high
            own = [val(ix["r4_excess_low_" + k][pos]) for k in "abw"]
            for i, (mass, mom) in enumerate(
                [(low, own), (high, [h("inc" + k) - w for k, w in zip("abw", own)])]
            ):
                cuts(
                    val(ix["r4_excess_miss"][4 * pos + 2 * i]),
                    sum(mom),
                    1,
                    p,
                    ph * mass,
                    mass,
                )
                cuts(
                    val(ix["r4_excess_miss"][4 * pos + 2 * i + 1]),
                    sum(mom[1:]),
                    f,
                    Wpack,
                    phW * mass,
                    mass,
                )
    return m
