"""Round-four incidence inequalities and separately chosen row slopes."""

from collections import defaultdict
from fractions import Fraction as F

from r2_certificates import Expr
from r3_bins import edges
from r3_certificates import make as inherited, SLOPES


class CoordinateNames(list):
    """The LP appends names and asks for their occurrence count in each orientation."""

    def __init__(self, names):
        from collections import Counter

        super().__init__(names)
        self.counts = Counter(names)

    def append(self, name):
        super().append(name)
        self.counts[name] += 1

    def count(self, name):
        return self.counts[name]


def make(
    box,
    T,
    refined=None,
    *,
    bins=6,
    envelopes=True,
    layers=3,
    generations=1,
    literal=False,
):
    m = inherited(
        box, T, refined, T, True, bins=bins, layers=layers, generations=generations
    )
    m.names = CoordinateNames(m.names)
    indices = defaultdict(list)
    for i, name in enumerate(m.names):
        indices[name].append(i)

    def get(name, side):
        i = indices[name][side]
        return Expr(m, {i: F(1)}, *m.bounds[i])

    for side in (0, 1):
        g = lambda name: get(name, side)
        r = lambda name: get(name, 1 - side)
        y = get("x" if side else "y", 0)
        f, z, L = map(g, ("f", "z", "L"))
        # Open neighbors of a selected isolated vertex lie outside its entire residual.
        I, J, j_w, j_b = map(g, ("I", "J", "inc_w", "inc_b"))
        iso, score, iso_w = map(g, ("iso", "iso_degree", "iso_w"))
        # s_g dominates both the block core and the packed incidence weight pointwise.
        for opp_demand, rho, phi, moment, open_budget in [
            (1, y, r("phi"), J, y * T - g("alpha") - g("bm")),
            (f, r("rhoW"), r("phiW"), j_w + j_b, y * g("w") - g("aw") - g("bvw")),
        ]:
            for K, c in SLOPES:
                m.ge(open_budget + K * moment, K * (opp_demand - rho / 2 - c * phi) * I)
        m.ge(y * (T - y) - g("aw") - g("bvw") + j_w, (1 - y) * I)
        # Each leftover residual R_i similarly forbids all open neighbors of its survivors.
        eta_b = m.var("r4_iso_b", 0, f.hi * g("b").hi)
        eta_a = score - iso_w - eta_b
        m.ge(eta_a, 0)
        m.ge(f * g("a"), eta_a)
        m.ge(y * iso + f * g("dup"), eta_a + eta_b)
        for suf in ("", "3", "4"):
            pw = g("Pw" + suf)
            P = g("P" + suf)
            for K, c in SLOPES:
                m.ge(
                    f * g("w") - g("zw") - pw + K * (iso_w + eta_b),
                    K * (f - r("rhoW") / 2 - c * r("phiW")) * iso,
                )
                m.ge(
                    f * T - g("zw") - g("az") - P + K * score,
                    K * (1 - y / 2 - c * r("phi")) * iso,
                )
            m.ge(f * (T - y) - g("zw") - pw + iso_w, (1 - y) * iso)
        # The block core uses some of the very same b-tokens as the residual core.
        for suffix in ("", "3", "4"):
            pb = g("Pb" + suffix)
            m.ge(g("bvb") + g("bvw") + f * (g("b") - g("bs")), pb)
            m.ge(g("inc_b") + g("inc_w") + f * (g("b") - g("I")), pb)
            # Truncate b to its distinct open blocks. Then j <= b0 <= y.
            m.ge(
                (f + y) * g("b")
                - y * g("I")
                + g("inc_b")
                + 2 * f * g("dup")
                + y * g("O"),
                2 * pb,
            )
        from r4_moments import add

        mm = add(m, g, y, g("a") + g("b") + g("w"))
        from r4_families import add as family_budgets

        family_open, family_a = family_budgets(
            m, g, r, get("y" if side else "x", 0), y, T, mm
        )
        regions = [f"bin_{group}{j}_" for group in "abw" for j in range(bins + 1)]
        moments = defaultdict(list)
        for stem in regions:
            h = lambda name: g(stem + name)
            a, b, w, C, O, du, I, bad, ja, jb, jw = map(
                h,
                ("a", "b", "w", "C", "O", "dup", "inc", "bad", "inca", "incb", "incw"),
            )
            cr = C + bad
            m.ge(f.hi * I + y.hi * O, jw)
            m.ge(z.hi * a + y.hi * cr, ja)
            m.ge(z.hi * b + y.hi * cr + (y.hi - z.lo) * du, jb)
            m.ge(z.hi * w + f.hi * cr + (y.hi - z.lo) * O, jw)
            m.ge(z.hi * (a + b + w) + L.hi * cr + y.hi * (O + du) / 2, ja + jb + jw)
            if literal:
                m.ge(f * I + y * O, jw)
                m.ge(z * a + y * cr, ja)
                m.ge(z * b + y * cr + (y - z) * du, jb)
                m.ge(z * w + f * cr + (y - z) * O, jw)
                m.ge(z * (a + b + w) + L * cr + y * (O + du) / 2, ja + jb + jw)
                if stem[4] == "a" or int(stem[5:-1]) > 0:
                    m.ge(z * h("N") + cr, I)
            # j <= b/l and z_g <= w_g. Tangents to Cauchy-Schwarz use only bounded moments.
            for k in (F(1, 16), F(1, 8), F(1, 4), F(1, 2), F(1), F(2), F(4)):
                m.ge(jb + k * k * h("zw"), 2 * k * (jw - y.hi * O))
                m.ge(jb + k * k * y.hi * a, 2 * k * ja)
            if stem[4] == "a" or int(stem[5:-1]) > 0:
                N = h("N")
                for k in (F(1, 32), F(1, 16), F(1, 8), F(1, 5), F(1, 4)):
                    m.ge(jb + k * k * N, 2 * k * I)
            if not envelopes:
                continue
            j = int(stem[5:-1])
            lo, hi = edges(bins)[j : j + 2]
            mu, ma, mb, mw = map(h, ("phi", "mua", "mub", "muw"))
            S = b + w - C - h("loss")
            pm = []
            for k, token in zip("abw", (a, b, w)):
                v = m.var("r4_" + stem + "P" + k, 0, hi * token.hi)
                m.ge(v, lo * token)
                m.ge(hi * token, v)
                moments[k].append(v)
                pm.append(v)
            pa, pb, pw = pm
            m.ge(jb + jw + f.hi * (b - I), pb)
            m.ge((f.hi + y.hi) * b - y.lo * I + jb + 2 * f.hi * du + y.hi * O, 2 * pb)
            clip = (1 + z.hi) / 2
            m.ge(clip * a + y.hi * (O + du) / 2, pa)
            m.ge(clip * b + y.hi * (O + du) / 2 + max(0, f.hi - clip) * du, pb)
            m.ge(clip * w + f.hi * (O + du) / 2 + max(0, f.hi - clip) * O, pw)
            weights = [
                ("core", S, pa + pb + pw, pb + pw),
                ("mu", mu, ma + mb + mw, mb + mw),
                ("inc", I, ja + jb + jw, jb + jw),
            ]
            for k, cap, limit in [
                ("e", f.hi, S + h("loss")),
                ("Y", f.hi, S + h("loss")),
                ("v", y.hi, b - du),
            ]:
                mass = m.var("r4_" + stem + k, 0, limit.hi)
                m.ge(limit, mass)
                own = []
                for name, token, qt, cost, extra in zip(
                    "abw", (a, b, w), (pa, pb, pw), (y.hi, y.hi, f.hi), (0, du, O)
                ):
                    val = m.var("r4_" + stem + k + name, 0, cap * token.hi)
                    m.ge(cap * token, val)
                    m.ge(cost * mass + cap * extra, val)
                    if k != "v":
                        m.ge(qt + cost * h("loss") + cap * extra, val)
                    moments[k + name].append(val)
                    own.append(val)
                va, vb, vw = own
                m.ge(y.hi * mass + cap * du, va + vb)
                m.ge(f.hi * mass + cap * (C + O), 2 * vw + vb)
                m.ge(vb + vw, lo * mass)
                m.ge(hi * mass + cap * (C + h("loss")), vb + vw)
                moments[k].append(mass)
                weights.append((k, mass, va + vb + vw, vb + vw))
            for key, mass, own_full, own_w in weights:
                for target, cover, rho, phi, own in [
                    ("full", F(1), y.hi, r("phi").hi, own_full),
                    ("w", f.lo, r("rhoW").hi, r("phiW").hi, own_w),
                ]:
                    # No valid assignment needs more than two units of normalized open load.
                    field = (
                        "Wmiss" if target == "w" and key in ("e", "Y", "v") else target
                    )
                    R = m.var("r4_" + stem + key + field, 0, 2 * T)
                    moments[
                        key
                        + (
                            "Wmiss"
                            if target == "w" and key in ("e", "Y", "v")
                            else target
                        )
                    ].append(R)
                    opp = r("phi" if target == "full" else "phiW")
                    credit = m.var(
                        "r4_" + stem + key + target + "credit", 0, opp.hi * mass.hi
                    )
                    m.ge(opp.hi * mass, credit)
                    if target == "full":
                        m.ge(credit, opp.lo * mass)
                    if literal:
                        if target == "full":
                            m.equal(credit, opp * mass)
                        else:
                            m.ge(opp * mass, credit)
                    moments[key + target + "credit"].append(credit)
                    for K, c in SLOPES:
                        m.ge(R + K * own + K * c * credit, K * (cover - rho / 2) * mass)
                        if literal and target == "w":
                            m.ge(
                                R + K * own + K * c * credit,
                                K * (f - r("rhoW") / 2) * mass,
                            )
                full = moments[key + "full"][-1]
                local = moments[key + ("Wmiss" if key in ("e", "Y", "v") else "w")][-1]
                cap = {
                    "mu": F(1, 2),
                    "core": f.hi,
                    "inc": y.hi,
                    "e": f.hi,
                    "Y": f.hi,
                    "v": y.hi,
                }[key]
                m.ge(full + own_full - own_w + cap * C, local + (y.lo - z.hi) * mass)
                bmoment = {"core": pb, "mu": mb, "inc": jb}.get(key)
                if bmoment is None:
                    bmoment = moments[key + "b"][-1]
                m.ge(full + own_full - own_w + bmoment, local + y.lo * mass)

        # Exact closed and open loads at the disjoint neighborhoods of the packed row centers.
        def share(group, field):
            return sum(g(f"bin_{group}{j}_{field}") for j in range(bins + 1))

        x = get("y" if side else "x", 0)
        cell = lambda i, j: get("cell_" + (j + i if side else i + j), 0)
        acell = cell("a", "a")
        AW = cell("a", "w")
        AB = cell("a", "b")
        PZ = AW - share("a", "O")
        PM = AB + AW - g("C_a")
        m.ge(x, share("a", "phi") + share("b", "phi"))
        m.ge(g("phiW"), share("w", "phi"))
        # s_g is the number of packed columns whose token rows miss g vertically.
        # b - sum s_g <= B - F0 - dup + dup = B-F0 by (8)'s cover count.
        # Directly: B >= F0 + b-s0, using the isolated packing cover of each residual.
        sbA = m.var("r4_s0_a", 0, AB.hi)
        m.ge(AB, sbA)
        m.ge(sbA, share("a", "inc"))
        m.ge(sbA, AB - g("B") + g("F0"))
        m.ge(x * y - acell - sbA, share("b", "inc"))
        m.ge(cell("b", "a"), share("b", "inc"))
        for suf, cap in [("", 2), ("3", 3), ("4", 4)]:
            loss = g("loss" + suf)
            in_ab = (
                sum(cell(i, j) for i in "ab" for j in "bw") - g("C_a") - g("C_b") - loss
            )
            m.ge(cap * (x * f - PZ), in_ab)
        m.ge(
            2 * (x * y - acell) - share("a", "inc"),
            AB + cell("b", "b") - g("b") + g("bs"),
        )
        # Packed incidence and isolated leftover representatives supported in B have zero
        # open load at every center belonging to the corresponding residual.
        eta = {i: m.var("r4_eta_" + i, 0, g("iso").hi) for i in "abw"}
        m.equal(sum(eta.values()), g("iso"))
        m.ge(x * f - PZ - PM, eta["b"])
        m.ge(cell("b", "w"), eta["b"])
        m.ge(PM, eta["a"])
        m.ge(f * g("rhoW"), eta["w"])
        m.ge(y * g("rhoW"), share("w", "inc"))
        for suf, cap in [("", 2), ("3", 3), ("4", 4)]:
            in_ab = (
                sum(cell(i, j) for i in "ab" for j in "bw")
                - g("C_a")
                - g("C_b")
                - g("loss" + suf)
            )
            m.ge(cap * (x * f - PZ) - (cap - 1) * eta["a"], in_ab)
        if envelopes:
            total = lambda k: sum(moments[k])
            for k, coord in [("e", "iso"), ("Y", "Y"), ("v", "bs")]:
                m.equal(total(k), g(coord))
                for tok, ex in [("a", 0), ("b", "D"), ("w", "O")]:
                    m.equal(total(k + tok), mm[k, tok] + (mm[k, ex] if ex else 0))
            for tag, key in [("i", "incw"), ("e", "eWmiss"), ("Y", "YWmiss")]:
                m.ge(family_open[tag] - family_a[tag], total(key))
                # A horizontally missed original packed center requires an open token
                # in its own center column. These tokens are disjoint from W tokens.
                mass = g({"i": "I", "e": "iso", "Y": "Y"}[tag])
                am = mm[tag, "a"]
                bm = mm[tag, "b"]
                m.ge(family_a[tag] + am + bm, y * mass)
            for i, cl in enumerate("abw"):
                m.equal(
                    eta[cl],
                    sum(v for j, v in enumerate(moments["e"]) if regions[j][4] == cl),
                )
            for key, field in [
                ("core", "S"),
                ("mu", "phi"),
                ("inc", "I"),
                ("e", "iso"),
                ("Y", "Y"),
                ("v", "bs"),
            ]:
                m.equal(total(key + "fullcredit"), r("phi") * g(field))
                m.ge(r("phiW") * g(field), total(key + "wcredit"))
                if key in ("core", "mu"):
                    m.ge(
                        g("local2" if key == "core" else "local0"),
                        total(key + "wcredit"),
                    )
            m.ge(family_open["e"], total("efull"))
            m.ge(family_open["Y"], total("Yfull"))
            m.ge(f * g("w") - g("zw") - g("Pw4"), total("eWmiss"))
            m.ge(f * g("w") - g("zw") - (mm["Y", "w"] + mm["Y", "O"]), total("YWmiss"))
            m.ge(2 * y * g("w") - 2 * g("aw") - g("inc_w") - g("bvw"), total("vWmiss"))
            m.ge(2 * y * T - 2 * g("alpha") - g("J") - g("bm"), total("vfull"))
            from r4_transport import add as transport

            idx = {
                i: [n for n, stem in enumerate(regions) if stem[4] == i] for i in "abw"
            }
            transport(m, g, cell, share, moments, idx, None, y, f, T)
            total = lambda k: sum(moments[k])
            m.ge(family_open["i"], total("incfull"))
            for k in "abw":
                m.equal(total(k), g("P" + k))
            m.ge(2 * f * g("w") - 2 * g("zw") - g("iso_w") - g("Pw"), total("corew"))
            m.ge(
                2 * f * (g("w") + g("b") + g("O"))
                - 3 * g("Pw")
                - 2 * g("Pb")
                - 2 * g("ZC")
                - g("iso_w"),
                total("corew"),
            )
            m.ge(
                2 * f * T
                - 3 * g("P")
                + 2 * (1 + z) * (g("b") + g("O"))
                + 2 * f * g("C")
                - g("iso_degree"),
                total("corefull"),
            )
            m.ge(g("w") - (g("mu") - g("mu_a") - g("mu_b")), total("muw"))
            m.ge(T - g("mu"), total("mufull"))
            m.ge(g("missing_mu"), total("mufull"))
            for k in ("core", "mu", "inc"):
                m.ge(total(k + "full"), total(k + "w"))
            m.ge(y * g("w") - g("aw") - g("bvw"), total("incw"))
            m.ge(y * T - g("alpha") - g("bm"), total("incfull"))
    if layers:
        from r4_layers import add as layer_rectangles

        layer_rectangles(m, get, get("t", 0), layers)
    from r4_small import add_prices

    return add_prices(m, T, extended=True)
