"""Higher-rank local covering inequalities from uniform fractional matching."""

from fractions import Fraction as F
from collections import defaultdict
from r2_certificates import Expr


def pairs():
    a, b = F(22, 91), F(51, 91)
    out = []
    for r in range(5, 21):
        gain = (r * a - 1) / (r - 1 + F(1, r))
        a, b = a - gain, b + (r - 1) * gain
        assert F(1, r + 1) < a < F(1, r)
        if r in (5, 6, 7, 8, 10, 12, 16, 20):
            out.append((1 / a, b))
    return tuple(out)


EXTRA = pairs()


def add(m, bins):
    ix = defaultdict(list)
    for i, n in enumerate(m.names):
        ix[n].append(i)

    def get(n, s):
        i = ix[n][s]
        return Expr(m, {i: F(1)}, *m.bounds[i])

    for s in (0, 1):
        g = lambda n: get(n, s)
        r = lambda n: get(n, 1 - s)
        p = get("x" if s else "y", 0)
        f = g("f")
        rho = r("rhoW")
        ph, phw = r("phi"), r("phiW")
        N = 3 * (bins + 1)
        stems = [f"bin_{cl}{j}_" for cl in "abw" for j in range(bins + 1)]
        for idx, st in enumerate(stems):
            h = lambda n: g(st + n)
            v = lambda n: g("r4_" + st + n)
            I = h("inc")
            cc = h("b") + h("w") - h("C") - h("loss")
            weights = [
                ("core", cc, [v("P" + k) for k in "abw"]),
                ("inc", I, [h("inc" + k) for k in "abw"]),
                ("mu", h("phi"), [h("mu" + k) for k in "abw"]),
            ] + [(k, v(k), [v(k + j) for j in "abw"]) for k in ("e", "Y", "v")]
            for tag, mass, mom in weights:
                for k, cover, pack, own in [
                    ("full", 1, p, sum(mom)),
                    ("w", f, rho, sum(mom[1:])),
                ]:
                    miss = v(
                        tag + ("Wmiss" if k == "w" and tag in ("e", "Y", "v") else k)
                    )
                    credit = v(tag + k + "credit")
                    for K, c in EXTRA:
                        m.ge(
                            miss + K * own + K * c * credit,
                            K * (cover - pack / 2) * mass,
                        )
            place = s * N + idx
            hi = get("r4_excess_mass", place)
            low = I - hi
            own = [get("r4_excess_low_" + k, place) for k in "abw"]
            for i, (mass, mom) in enumerate(
                [(low, own), (hi, [h("inc" + k) - w for k, w in zip("abw", own)])]
            ):
                for j, (cover, pk, opt, cost) in enumerate(
                    [(1, p, ph, sum(mom)), (f, rho, phw, sum(mom[1:]))]
                ):
                    miss = get("r4_excess_miss", place * 4 + 2 * i + j)
                    for K, c in EXTRA:
                        m.ge(miss + K * cost, K * (cover - pk / 2 - c * opt) * mass)
    return m
