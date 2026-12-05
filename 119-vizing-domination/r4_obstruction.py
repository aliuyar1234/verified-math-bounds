"""Verify one rational obstruction, including its projections onto coarser bins and layers."""

from collections import defaultdict
from fractions import Fraction as F
import importlib
import re
import sys
from r3_curves import verify as inherited_squares
from r4_squares import curves
from r4_model import make
from r4_complete import add
from r4_replay import evaluate, check


def layer_pairs(levels):
    return [
        (i, j) for i in range(levels + 1) for j in range(levels + 1) if i >= 2 or j >= 2
    ]


def run(data):
    t, x = F(data.T), F(data.X)
    full = data.LEVELS
    fine = getattr(data, "BINS", 6)
    if fine not in (6, 12):
        raise ValueError("unrecognized bin subdivision")
    if full != 5 or data.VARIANT not in ("local", "deep"):
        raise ValueError("unrecognized five-layer obstruction model")
    equilibrium = max(F(0), (x * (2 - x) - (3 * t - 2 + x)) / (1 - x))
    if F(data.ANCHORS["boost"]) != equilibrium:
        raise ValueError("the symmetric packing-exchange fixed point is not attained")
    anchors = {(n, s): (F(q), F(q)) for n, q in data.ANCHORS.items() for s in (0, 1)}
    anchors.update({k: (F(q), F(q)) for k, q in data.LAYER_PINS.items()})

    def append(model, bins, levels):
        from r4_slopes import add as ranks
        from r4_missing import add as missed
        from r4_hou import add as covers
        from r4_local_moments import add as local_moments

        add(model, t, bins)
        ranks(model, bins)
        missed(model, bins)
        covers(model, bins, levels)
        local_moments(model, bins)
        if data.VARIANT == "deep":
            from r4_row_products import add as row_products
            from r4_deep_bins import add as higher_cores

            row_products(model, bins)
            higher_cores(model, bins)
        return model

    model = append(make((x,) * 4, t, anchors, bins=fine, layers=full), fine, full)
    if model.factors:
        raise ValueError("incomplete witness anchors")
    values = [F(q) for q in data.VALUES]
    check(model, values)
    by = defaultdict(list)
    for n, v in zip(model.names, values):
        by[n].append(v)
    from r4_param import close

    for (name, side), (lo, hi) in close((x,) * 4, t, anchors).items():
        if not lo <= by[name][side] <= hi:
            raise ArithmeticError("violated partition interval", name, side)

    if data.VARIANT == "deep" and t == F(6999, 10000):
        budgets = {key: by[key][0] for key in ("A", "B", "C", "E")}
        for row_class in "abw":
            budgets["C_" + row_class] = sum(
                by[f"bin_{row_class}{j}_C"][0] for j in range(fine + 1)
            )
        print(
            "first-orientation budget, lower endpoints in units of 1/100000",
            {key: value * 100000 // 1 for key, value in budgets.items()},
            flush=True,
        )

    widths = {
        "r4_excess_mass": 1,
        "r4_excess_miss": 4,
        **{"r4_excess_low_" + k: 1 for k in "abw"},
        **{"r4_partition_cost_" + k: v for k, v in [("i", 2), ("e", 1), ("Y", 1)]},
    }

    def source_bins(j, bins):
        if j == bins:
            return (fine,)
        width = fine // bins
        return range(j * width, (j + 1) * width)

    table = layer_pairs(full)
    tags = tuple(k + str(i) for i in range(full) for k in ("p", "b")) + ("tail",)

    def val(n, idx, bins, levels):
        if bins != fine:
            if n in widths:
                multiple = widths[n]
                region, term = divmod(idx, multiple)
                side, within = divmod(region, 3 * (bins + 1))
                cl, j = divmod(within, bins + 1)
                return sum(
                    by[n][((side * 3 + cl) * (fine + 1) + k) * multiple + term]
                    for k in source_bins(j, bins)
                )
            hit = re.fullmatch(r"(.*bin_[abw])(\d+)_(.*)", n)
            if hit:
                return sum(
                    by[hit[1] + str(k) + "_" + hit[3]][idx]
                    for k in source_bins(int(hit[2]), bins)
                )
        if levels != full:
            expand = lambda s: tags[2 * levels :] if s == "tail" else (s,)
            match = re.fullmatch(r"r4_cover_u_(p[0-9]+|b[0-9]+|tail)", n)
            if match:
                return sum(by["r4_cover_u_" + k][idx] for k in expand(match[1]))
            hit = re.fullmatch(r"layer_(p\d+|b\d+|tail)_(p\d+|b\d+|tail)", n)
            if hit:
                return sum(
                    by["layer_" + a + "_" + b][idx]
                    for a in expand(hit[1])
                    for b in expand(hit[2])
                )
            hit = re.fullmatch(r"(direction_p\d+_|r4_layer_mu\d+_)(p\d+|b\d+|tail)", n)
            if hit:
                return sum(by[hit[1] + k][idx] for k in expand(hit[2]))
            if n in ("r4_layer_U", "r4_layer_V", "r4_layer_corr"):
                return by[n][table.index(layer_pairs(levels)[idx])]
        return by[n][idx]

    for bins, levels, literal in [
        (2, 3, False),
        (2, 3, True),
        (2, 4, True),
        (2, 5, True),
        (6, 3, False),
        (6, 3, True),
        (6, 4, True),
        (6, 5, True),
        *([(fine, 5, True)] if fine != 6 else []),
    ]:
        m = append(
            make((x,) * 4, t, bins=bins, layers=levels, literal=literal), bins, levels
        )
        at = defaultdict(int)
        vs = []
        for i, n in enumerate(m.names):
            if n == "product":
                a, b = m.factors[i]
                q = evaluate(a, vs) * evaluate(b, vs)
            else:
                q = val(n, at[n], bins, levels)
                at[n] += 1
            vs.append(q)
        check(m, vs)
        print(
            "rational model",
            bins,
            "bin subdivisions",
            levels,
            "layers, literal",
            literal,
            "coordinates",
            len(vs),
            "rows",
            len(m.rows),
            flush=True,
        )
    from r4_cheapmodel import make as inexpensive
    from r4_small import make as first

    for factory in (first, inexpensive):
        m = factory((x,) * 4, t, anchors)
        vs = []
        at = defaultdict(int)
        for i, n in enumerate(m.names):
            if n == "product":
                a, b = m.factors[i]
                q = evaluate(a, vs) * evaluate(b, vs)
            else:
                q = val(n, at[n], 6, 2)
                at[n] += 1
            vs.append(q)
        check(m, vs)
        print(
            "rational supporting model",
            factory.__module__,
            len(vs),
            "coordinates",
            len(m.rows),
            "rows",
            flush=True,
        )
    byside = {(n, s): q for n, vals in by.items() for s, q in enumerate(vals)}
    count = inherited_squares(byside, x, x)
    for label, n, z, h in curves(lambda n, s: by[n][s], x, fine):
        if min(n, z) < 0 or n * z < max(F(0), h) ** 2:
            raise ArithmeticError("violated continuous square", label)
        count += 1
    print(
        "rational obstruction",
        t,
        "x=y",
        x,
        "exact continuous square bounds",
        count,
        flush=True,
    )

    if data.VARIANT == "local":
        from r4_row_products import add as products

        start = len(model.rows)
        products(model, fine)
        gaps = [-q for row in model.rows[start:] if (q := evaluate(row, values)) < 0]
        print(
            "additional row-product inequalities violated by this vector",
            len(gaps),
            flush=True,
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    run(
        importlib.import_module(sys.argv[1] if len(sys.argv) > 1 else "r4_witness_data")
    )
