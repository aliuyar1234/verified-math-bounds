"""Successive maximum packings of residual demands, with directional misses."""


def add_layers(m, a, b, cells, t, slopes, nlevels=3):
    ge, eq = m.ge, m.equal
    levels = range(nlevels)
    tags = tuple(j for i in levels for j in ("p" + str(i), "b" + str(i))) + ("tail",)

    def grp(j):
        return "a" if j == "p0" else "b" if j == "b0" else "w"

    table = {
        (i, j): m.var("layer_" + i + "_" + j, 0, cells[grp(i), grp(j)].hi)
        for i in tags
        for j in tags
    }
    for i in "abw":
        for j in "abw":
            eq(
                sum(v for (u, w), v in table.items() if grp(u) == i and grp(w) == j),
                cells[i, j],
            )

    def side(q, r, rev):
        pack = [q["x"], q["rhoW"]]
        demand = [q["x"].cast(1), r["f"]]
        phi = [q["phi"], q["phiW"]]
        for i in range(2, nlevels + 1):
            pack.append(m.var("layer_pack" + str(i), 0, pack[-1].hi))
            demand.append(m.var("layer_demand" + str(i), 0, demand[-1].hi))
            phi.append(m.var("layer_phi" + str(i), 0, phi[-1].hi))
            ge(pack[i - 1], pack[i])
            ge(phi[i - 1], phi[i])
            ge(demand[i - 1], demand[i])
            ge(demand[i], demand[i - 1] - pack[i - 1])
            ge(demand[i], pack[i])
            ge(2 * phi[i], pack[i])
        for i in levels:
            ge(2 * phi[i], pack[i] + pack[i + 1])

        def val(A, B):
            return sum(
                (table[j, i] if rev else table[i, j] for i in A for j in B),
                q["x"].cast(0),
            )

        def tail(i):
            return tags[2 * i :]

        def allowed(i):
            return tuple(j for j in tags if j not in tags[: 2 * i : 2])

        for i in levels:
            amt = val(["p" + str(i)], tags)
            ge(amt, (2 - q["y"] + q.get("boost", 0)) * pack[i] - (3 * t - 2 + q["y"]))
        # Charge credits to the disjoint selected rows in W, only once.
        tailcenters = tags[2 : 2 * nlevels : 2]
        ge(
            (1 + q["z"]) * sum(pack[1:nlevels])
            + val(tailcenters, ["p0"])
            + q["cparts"][2]
            + q["O"]
            + q["dup"],
            2 * val(tailcenters, tags),
        )
        return dict(
            pack=pack, demand=demand, phi=phi, val=val, tail=tail, allowed=allowed
        )

    G, H = side(a, b, False), side(b, a, True)
    pairmiss = []
    for q, r in [(G, H), (H, G)]:
        val = q["val"]
        miss = {}
        for i in levels:
            p = "p" + str(i)
            open_rows = tags[1 : 2 * i + 2 : 2]
            for j in tags:
                u = m.var("direction_" + p + "_" + j, 0, t.hi)
                ge(val(open_rows, [j]), u)
                miss[i, j] = u
            for j in levels:
                other = "p" + str(j)
                ge(
                    miss[i, other],
                    q["pack"][i] * r["pack"][j]
                    - val([p], (other,) + tags[1 : 2 * j + 2 : 2]),
                )
            for j in range(nlevels + 1):
                for K, c in slopes:
                    ge(
                        sum(miss[i, h] for h in r["tail"](j))
                        + K * val([p], r["allowed"](j)),
                        K
                        * (r["demand"][j] - r["pack"][j] / 2 - c * r["phi"][j])
                        * q["pack"][i],
                    )
        for i in range(nlevels + 1):
            for j in range(nlevels + 1):
                for K, c in slopes:
                    ge(
                        K * val(q["allowed"](i), r["tail"](j))
                        + val(q["tail"](i), r["allowed"](j)),
                        K
                        * (q["demand"][i] - q["pack"][i] / 2 - c * q["phi"][i])
                        * r["demand"][j],
                    )
        pairmiss.append(miss)
    for i in range(nlevels + 1):
        for j in range(nlevels + 1):
            # Two complementary half-packing weights on a residual rectangle.
            rhs = G["val"](G["allowed"](i), H["tail"](j)) + G["val"](
                G["tail"](i), H["allowed"](j)
            )
            ge(
                rhs + 2 * G["phi"][i] * H["phi"][j],
                (2 * H["demand"][j] - H["pack"][j]) * G["phi"][i]
                + (2 * G["demand"][i] - G["pack"][i]) * H["phi"][j],
            )
    for i in levels:
        for j in levels:
            ge(
                G["pack"][i] * H["pack"][j],
                pairmiss[0][i, "p" + str(j)]
                + pairmiss[1][j, "p" + str(i)]
                + table["p" + str(i), "p" + str(j)],
            )
