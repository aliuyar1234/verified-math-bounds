"""List the continuous row square bounds behind the finite rational cuts."""

from itertools import combinations


def curves(get, x, bins=6):
    mass = "abwpr sivmeY".replace(" ", "")
    for s in (0, 1):
        g = lambda n: get(n, s)
        for i, j in combinations(mass, 2):
            yield (
                f"row {s} {i}{j}",
                g("r4_moment_" + i + i),
                g("r4_moment_" + j + j),
                g("r4_moment_" + i + j),
            )
        for cl in "abw":
            for j in range(bins + 1):
                h = lambda k: g(f"bin_{cl}{j}_" + k)
                # Round 3 already enumerates these row-count bounds for its first seven bins.
                if j >= 7:
                    yield f"bin {s} {cl}{j} touch", h("N"), h("zw"), h("w") - h("O")
                yield f"bin {s} {cl}{j} w", h("zw"), h("incb"), h("incw") - x * h("O")
                yield f"bin {s} {cl}{j} a", x * h("a"), h("incb"), h("inca")
                if cl == "a" or j:
                    yield f"bin {s} {cl}{j} n", h("N"), h("incb"), h("inc")
