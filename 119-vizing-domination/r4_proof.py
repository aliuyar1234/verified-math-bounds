"""Pure rational Farkas proof format for fixed-slice parameter boxes."""

from collections import defaultdict
from fractions import Fraction as F
from math import ceil, floor

DEN = 1 << 40
RES = 1000000


def require_rational(m):
    if any(type(x) not in (int, F) for pair in m.bounds for x in pair):
        raise TypeError("nonrational coordinate endpoint")
    if any(type(x) not in (int, F) for row in m.rows for x in row.values()):
        raise TypeError("nonrational certificate coefficient")


def bound(m, idx, sign, ray):
    if idx is not None and (type(idx) is not int or not 0 <= idx < len(m.bounds)):
        raise ValueError("invalid bounded objective")
    # Rows have the sign r(x)>=0. Subtract a nonnegative combination from the objective.
    integers = {idx: sign * DEN} if idx is not None else {}
    fractions = {}
    cache = getattr(m, "_r4_integer_rows", None)
    if cache is None:
        cache = m._r4_integer_rows = {}
    key = -1
    for delta, coef in ray:
        if type(delta) is not int or delta < 1 or type(coef) is not int or coef < 1:
            raise ValueError("invalid multiplier")
        key += delta
        if key not in cache:
            cache[key] = tuple(
                (i, k.numerator, k.denominator) for i, k in m.rows[key].items()
            )
        for i, numerator, denominator in cache[key]:
            if denominator == 1:
                integers[i] = integers.get(i, 0) - coef * numerator
            else:
                term = (i, denominator)
                fractions[term] = fractions.get(term, 0) - coef * numerator
    for (i, denominator), numerator in fractions.items():
        if numerator:
            integers[i] = integers.get(i, 0) + F(numerator, denominator)
    c = F(integers.pop(-1, 0))
    return (c + sum(k * m.bounds[i][k < 0] for i, k in integers.items())) / DEN


def rounded(lo, hi, sign, value):
    if sign == 1:
        return max(lo, F(floor(value * RES), RES)), hi
    return lo, min(hi, F(ceil(-value * RES), RES))


def parameters(m):
    seen = defaultdict(int)
    keys = {}
    for i, n in enumerate(m.names):
        keys[i] = (n, seen[n])
        seen[n] += 1
    return keys


# Every coordinate transferred between models has the same graph meaning in each stage.
COMMON_NAMES = set(
    "phi z f L S A B C E a loss P Pw Pb Y JY O dup defect alt_r alt_z alt_f "
    "alt_a I J mu S3 S4 P3 P4 local0 local2 phiW rhoW scored_phiW scored_pxW "
    "iso iso_degree layer_demand2 layer_demand3 layer_pack2 gen0_scored_phiW "
    "gen0_next_p gen0_next_z".split()
)


def build(stage, box, t, ref):
    from r3_compact import compact
    from r4_model import make
    from r4_param import close
    from r4_scale import scaled

    if stage in ("s", "s0"):
        from r4_small import make as small

        m = small(box, t, ref)
        return m, m if stage == "s0" else compact(m)
    if stage in ("c", "c2"):
        from r3_certificates import make as inherited

        m = inherited(
            box,
            t,
            ref,
            t,
            True,
            bins=0,
            layers=2,
            scored=(stage == "c2"),
            generations=0,
        )
        return m, compact(m)
    if stage in ("j", "f"):
        m = make(box, t, ref, bins=2 if stage == "j" else 6)
        return m, compact(m)

    refined = close(box, t, ref)
    if stage == "z":
        from r4_cheapmodel import make as inexpensive

        m = inexpensive(box, t, refined)
        return m, scaled(m)
    if stage in ("l", "L", "d"):
        m = make(
            box,
            t,
            refined,
            bins=6 if stage == "L" else 2,
            literal=True,
            layers=4 if stage == "d" else 3,
        )
        return m, compact(m)

    if stage not in (
        "w",
        "W",
        "o",
        "O",
        "g",
        "G",
        "q",
        "Q",
        "d2",
        "d6",
        "b2",
        "b6",
        "b12",
    ):
        raise ValueError(f"unknown proof stage {stage}")
    from r4_complete import add as complete

    extended = stage in ("g", "G", "q", "Q", "d2", "d6", "b2", "b6", "b12")
    bins = (
        12 if stage == "b12" else 6 if stage.isupper() or stage in ("d6", "b6") else 2
    )
    levels = 4 if extended else 3
    m = make(box, t, refined, bins=bins, layers=levels, literal=True)
    complete(m, t, bins)
    if extended:
        from r4_slopes import add as ranks
        from r4_missing import add as missed
        from r4_hou import add as covers

        ranks(m, bins)
        missed(m, bins)
        covers(m, bins, levels)
    if stage in ("o", "O", "q", "Q", "d2", "d6", "b2", "b6", "b12"):
        from r4_local_moments import add as local_moments

        local_moments(m, bins)
    if stage in ("d2", "d6", "b2", "b6", "b12"):
        from r4_row_products import add as row_products

        row_products(m, bins)
    if stage in ("b2", "b6", "b12"):
        from r4_deep_bins import add as deep

        deep(m, bins)
    return m, scaled(m)


def replay_node(box, t, ref, record):
    from r2_certificates import EmptyBox

    ref = ref.copy()
    groups, outcome = record
    for step, (stage, ops) in enumerate(groups):
        try:
            m, p = build(stage, box, t, ref)
        except EmptyBox:
            if outcome != "reject" or step + 1 != len(groups) or ops != ["empty"]:
                raise
            return True, ref
        require_rational(p)
        table = parameters(m)
        for position, op in enumerate(ops):
            if op == "empty":
                raise ValueError("unreproduced construction contradiction")
            if len(op) not in (3, 4):
                raise ValueError("invalid proof operation")
            i, sgn, ray = op[:3]
            if type(sgn) is not int or sgn not in (-1, 1):
                raise ValueError("invalid objective orientation")
            if i is None:
                if bound(p, None, 1, ray) <= 0:
                    raise ValueError("invalid rational contradiction")
                if (
                    outcome != "reject"
                    or position + 1 != len(ops)
                    or step + 1 != len(groups)
                ):
                    raise ValueError("premature rejection")
                return True, ref
            if (
                type(i) is not int
                or not 0 <= i < len(m.names)
                or m.names[i] == "product"
            ):
                raise ValueError("invalid coordinate tightening")
            k = table[i]
            if (
                k[0] not in COMMON_NAMES
                or k[1] not in (0, 1)
                or m.names.count(k[0]) != 2
            ):
                raise ValueError("unsupported physical coordinate", k)
            j = p.orig[i] if p is not m else i
            old = ref.get(k, m.bounds[i])
            old = max(old[0], m.bounds[i][0]), min(old[1], m.bounds[i][1])
            certified = bound(p, j, sgn, ray)
            if len(op) == 4:
                # The smaller stored combination may prove a stronger bound. Reuse
                # only the outward-rounded endpoint at which the next model was built.
                if type(op[3]) is not int:
                    raise ValueError("invalid recorded endpoint")
                requested = F(op[3], RES)
                if certified < requested:
                    raise ValueError("unsupported recorded endpoint")
                certified = requested
            ref[k] = rounded(*old, sgn, certified)
            if ref[k][0] > ref[k][1]:
                if (
                    outcome != "reject"
                    or position + 1 != len(ops)
                    or step + 1 != len(groups)
                ):
                    raise ValueError("premature bound rejection")
                return True, ref
    if outcome != "split":
        raise ValueError("missing contradiction")
    return False, ref
