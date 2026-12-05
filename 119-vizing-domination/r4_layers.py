"""All local covering slopes in the two-direction inequality on every residual rectangle."""

from r3_certificates import SLOPES


def add(m, get, t, levels):
    tags = tuple(v + str(i) for i in range(levels) for v in ("p", "b")) + ("tail",)
    tail = lambda i: tags[2 * i :]
    allowed = lambda i: tuple(k for k in tags if k not in tags[: 2 * i : 2])

    def cell(a, b):
        return get("layer_" + a + "_" + b, 0)

    def area(rows, cols):
        return sum(cell(i, j) for i in rows for j in cols)

    parts = []
    for side in (0, 1):
        g = lambda n: get(n, side)
        r = lambda n: get(n, 1 - side)
        X = get("y" if side else "x", 0)
        Y = get("x" if side else "y", 0)
        sideparts = []
        for i in range(levels + 1):
            cover = [t.cast(1), r("f")][i] if i < 2 else g("layer_demand" + str(i))
            pack = [X, g("rhoW")][i] if i < 2 else g("layer_pack" + str(i))
            phi = [g("phi"), g("phiW")][i] if i < 2 else g("layer_phi" + str(i))
            vals = {}
            for k in tags:
                count = area((k,), tail(i)) if side else area(tail(i), (k,))
                v = m.var("r4_layer_mu" + str(i) + "_" + k, 0, count.hi / 2)
                m.ge(count / 2, v)
                vals[k] = v
            a = vals["p0"]
            b = vals["b0"]
            w = sum(vals[k] for k in tail(1))
            d = a + b + w
            if i == 0:
                m.equal(a, g("mu_a"))
                m.equal(b, g("mu_b"))
                m.equal(d, g("mu"))
            if i == 1:
                for key, z in zip("abw", (a, b, w)):
                    m.equal(z, g("Wmu_" + key))
            m.ge(Y * phi + g("dup") / 2, a + b)
            m.ge(g("f") * phi + (g("C") + g("O")) / 2, 2 * w + b)
            m.ge(g("L") * phi + g("defect") / 4, d)
            sideparts.append((cover, pack, phi, vals))
        parts.append(sideparts)
    for side in (0, 1):

        def val(A, B):
            return area(B, A) if side else area(A, B)

        for i in range(levels):
            P = ("p" + str(i),)
            psize = parts[side][i][1]
            for j, (f, q, phi, _) in enumerate(parts[1 - side]):
                E = tail(j)
                plus = allowed(j)
                own = val(P, plus)
                ownE = val(P, E)
                tot = val(tags, plus)
                totE = val(tags, E)
                opened = sum(get("direction_p" + str(i) + "_" + k, side) for k in plus)
                residual = parts[side][1][0] if i == 0 else 1 - psize
                for K, c in SLOPES:
                    m.ge(
                        K * (tot - own - opened) + totE - ownE,
                        K * (f - q / 2 - c * phi) * residual,
                    )
    for i, (f, p, s, alpha) in enumerate(parts[0]):
        for j, (h, q, ss, beta) in enumerate(parts[1]):
            if i < 2 and j < 2:
                continue
            tv = area(allowed(i), tail(j))
            th = area(tail(i), allowed(j))
            own = sum(alpha[k] for k in allowed(j))
            own2 = sum(beta[k] for k in allowed(i))
            n = sum(alpha[k] for k in tail(j))
            n2 = sum(beta[k] for k in tail(i))
            corr = m.var("r4_layer_corr", 0, t.hi / 4)
            m.ge(n / 2, corr)
            m.ge(n2 / 2, corr)
            U = m.var("r4_layer_U", 0, t.hi)
            V = m.var("r4_layer_V", 0, t.hi)
            m.ge(tv - n, U)
            m.ge(th - n2, V)
            for K, c in SLOPES:
                m.ge(U + K * own, K * (h - q / 2 - c * ss) * s)
                m.ge(V + K * own2, K * (f - p / 2 - c * s) * ss)
            m.ge(s * ss + (tv + th) / 2 - own - own2 - (n + n2) / 2 + corr, (U + V) / 2)
