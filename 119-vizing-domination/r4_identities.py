"""Use the same affine definition on both sides of each lifted graph product."""

from fractions import Fraction as F
from collections import defaultdict
from r2_certificates import Expr


def add(m, t, bins, global_only=False):
    ix = defaultdict(list)
    for i, name in enumerate(m.names):
        ix[name].append(i)

    def val(i):
        return Expr(m, {i: F(1)}, *m.bounds[i])

    def get(n, s=0):
        return val(ix[n][s])

    rules = {}
    for s in (0, 1):
        p = get("x" if s else "y")
        q = lambda n: get(n, s)
        for prefix, pn in [("", None), ("alt_", "r"), ("gen0_next_", "p")]:
            if prefix + "z" not in ix:
                continue
            z = q(prefix + "z")
            pp = p if pn is None else q(prefix + pn)
            sub = lambda k, v: rules.__setitem__(ix[prefix + k][s], v)
            sub("f", 1 - pp + z)
            sub("w", t - pp - q(prefix + "A"))
            sub("S", t - q(prefix + "a") - q(prefix + "C") - q(prefix + "loss"))
            if not prefix:
                sub("L", (1 + p + z) / 2)
                for k in ("3", "4"):
                    if "S" + k in ix:
                        sub("S" + k, t - q("a") - q("C") - q("loss" + k))
                sub("defect", q("C") + q("dup") + q("O"))
                if "inc_a" in ix:
                    sub("J", q("inc_a") + q("inc_b") + q("inc_w"))
    for i, (a, b) in tuple(m.factors.items()):
        if a.keys() == {-1} or b.keys() == {-1} or len(a) != 1 or len(b) != 1:
            continue
        j, k = next(iter(a)), next(iter(b))
        if min(j, k) < 0 or not (j in rules or k in rules) or a[j] != 1 or b[k] != 1:
            continue
        aa = rules.get(j) or val(j)
        bb = rules.get(k) or val(k)
        m.equal(val(i), aa * bb)
    if global_only:
        return m
    n = 3 * (bins + 1)
    for s in (0, 1):
        p = get("x" if s else "y")
        q = lambda name: get(name, s)
        r = lambda name: get(name, 1 - s)
        stems = [f"bin_{cl}{j}_" for cl in "abw" for j in range(bins + 1)]

        def sliced(key, scale=1):
            ids = ix[key][s * n * scale : (s + 1) * n * scale]
            return [val(i) for i in ids]

        high = sliced("r4_excess_mass")
        low = [q(st + "inc") - h for st, h in zip(stems, high)]
        # One global census comes first, followed by scored and next-generation copies.
        idx = s * (len(ix["r4_bg_mass"]) // 2)
        true_low = get("r4_bg_mass", idx)
        cost = get("r4_bg_cost", idx)
        m.equal(sum(low), true_low)
        moment = [sliced("r4_excess_low_" + k) for k in "abw"]
        m.equal(sum(sum(v) for v in moment), cost)
        miss = sliced("r4_excess_miss", 4)
        for j in (0, 1):
            m.ge(get("r4_bg_open", idx * 2 + j), sum(miss[j * 2 :: 4]))
        for parameter in [p, q("z"), q("f"), r("phi"), r("phiW"), r("rhoW")]:
            m.equal(sum(parameter * u for u in low), parameter * true_low)
            m.equal(sum(parameter * u for u in high), parameter * (q("I") - true_low))
        for key, global_key in [
            ("a", "a"),
            ("b", "b"),
            ("w", "w"),
            ("C", "C"),
            ("O", "O"),
            ("dup", "dup"),
            ("inc", "I"),
        ]:
            children = [q(st + key) for st in stems]
            for multiplier in [p, q("z"), q("f")]:
                m.equal(
                    sum(multiplier * v for v in children), multiplier * q(global_key)
                )
    return m
