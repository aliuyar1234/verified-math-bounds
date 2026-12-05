"""Localize the open-neighbor token supply in the three packing row classes."""

from fractions import Fraction as F


def add(m, g, cell, share, parts, idx, groups, y, f, T):
    # The only absent open edges between the three classes are aa,aw,wa.
    for key in ("core", "mu", "inc"):
        for target in ("w", "full"):
            types = "w" if target == "w" else "abw"
            R = {i: sum(parts[key + target][j] for j in idx[i]) for i in "abw"}
            budget = {}
            for i in "abw":
                d = sum(cell(i, j) for j in types)
                if key == "mu":
                    own = sum(share(i, "mu" + j) for j in types)
                    u = d - own
                elif key == "core":
                    own = sum(parts[j][k] for j in types for k in idx[i])
                    # Contribution from z_g times the selected tokens; for all token types
                    # retaining only the W contribution is valid.
                    u = 2 * f.hi * d - 2 * share(i, "zw") - own
                else:
                    own = sum(share(i, "inc" + j) for j in types)
                    u = y.hi * d - own
                budget[i] = u
            m.ge(budget["b"], R["a"])
            m.ge(budget["b"] + budget["w"], R["a"] + R["w"])
            # Every row in B sees a unique packed center. Its weight is individually capped.
            cap = F(1, 2) if key == "mu" else y.hi if key == "inc" else f.hi
            m.ge(cap * sum(cell("b", j) for j in types), R["a"])
            m.ge(
                g("missing_mu"), sum(R.values())
            ) if key == "mu" and target == "full" else None
