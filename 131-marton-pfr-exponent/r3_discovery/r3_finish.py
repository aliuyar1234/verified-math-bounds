"""Reconstruct rational bootstrap and transfer identities on a sparse support menu."""

import json
from pathlib import Path
from math import ceil
import argparse
from r3_search import *
from r2_search import freeze
from fractions import Fraction
from collections import defaultdict


def round_up(x, scale=10**7):
    return F(ceil(x * scale), scale)


def save(d, p):
    Path(p).write_text(json.dumps(d, separators=(",", ":")))


def make(mode, paths):
    s = old.Search.empty(mode)
    for n in old.stored_names(str(ROOT / "r2_weights.json"), mode):
        register(s, n)
    for path in paths:
        for n in json.loads(Path(path).read_text()).get(mode, []):
            register(s, freeze(n))
    return s


def exact(p, norm, tag, target=None):
    """Retry a degenerate numerical basis before reconstructing exact multipliers."""
    for tol, solver, strategy in [
        (1e-8, "simplex", 1),
        (1e-10, "simplex", 1),
        (1e-10, "simplex", 4),
        (1e-10, "ipm", 1),
    ]:
        h = p.h
        h.setOptionValue("primal_feasibility_tolerance", tol)
        h.setOptionValue("dual_feasibility_tolerance", tol)
        h.setOptionValue("simplex_strategy", strategy)
        h.setOptionValue("solver", solver)
        if tol < 1e-8:
            h.clearSolver()
        _, _, sol = p.solve(norm)
        for eps in (1e-8, 1e-10, 1e-12, 1e-15, 0):
            ids = [
                p.active[j]
                for j, w in enumerate(sol.row_dual[: len(p.active)])
                if w < -eps
            ]
            try:
                bound, dual = recover_dual(p.rows, norm, ids)
            except (ValueError, AssertionError) as err:
                reason = repr(err)
                continue
            return dict(
                id=tag,
                mode=p.s.mode,
                bound=str(bound),
                target=target,
                weights=[(n, str(w)) for n, w in dual],
            )
    # Tiny signed dual values can hide nonzero rational coefficients. Recover
    # every nonbasic row, then relax rows with a negative exact multiplier.
    from r1_cert import solve_exact

    h = p.h
    h.setOptionValue("solver", "simplex")
    h.setOptionValue("simplex_strategy", 1)
    disabled = set()
    try:
        for iteration in range(50):
            _, _, sol = p.solve(norm)
            basis = h.getBasis().row_status[: -p.extra]
            ids = [
                p.active[j]
                for j, b in enumerate(basis)
                if j not in disabled and b != highspy.HighsBasisStatus.kBasic
            ]
            rows = [p.rows[j][1] for j in ids] + [times(-1, norm)]
            eq = {}
            for i, r in enumerate(rows):
                for k, v in r.items():
                    eq.setdefault(k, {})[i] = v
            vs, _ = solve_exact(
                [(r, -goal.get(k, 0)) for k, r in sorted(eq.items())], len(rows)
            )
            negative = [j for j, v in zip(ids, vs) if v < 0]
            if not negative:
                return dict(
                    id=tag,
                    mode=p.s.mode,
                    bound=str(vs[-1]),
                    target=target,
                    weights=[(p.rows[j][0], str(v)) for j, v in zip(ids, vs) if v],
                )
            for j in negative:
                i = p.active.index(j)
                disabled.add(i)
                h.changeRowBounds(i, -highspy.kHighsInf, highspy.kHighsInf)
    finally:
        for i in disabled:
            h.changeRowBounds(i, 0, highspy.kHighsInf)
    raise ValueError(f"{tag}: {reason}")


def certify(args):
    d = json.loads(Path(args.seed).read_text())
    c = F(d["c"])
    ab = [tuple(map(F, a)) for a in d["curve"]]
    d["identities"] = []
    for mode in ("outer", "inner"):
        s = make(mode, args.menus)
        if mode == "inner":
            s.push(("x",))
            s.push(("s",))
        p = StaticSolver(s, c, ab)
        for j, target in enumerate(ab if mode == "inner" else [None]):
            norm = lin((target[0], xx), (target[1], ss)) if target else s.m.primary()
            e = exact(
                p, norm, "branch" + str(j) if target else mode, j if target else None
            )
            assert F(e["bound"]) < (1 if target else c), e["id"]
            d["identities"].append(e)
            print(e["id"], float(F(e["bound"])), len(e["weights"]), flush=True)
    save(d, args.output)


def price_mixtures(s, c, ab, general, meta):
    """Price complete two-component ensembles on the current solution."""
    p = StaticSolver(s, c, ab, general)
    _, _, sol = p.solve(s.m.primary())
    y = sol.col_value

    def val(r):
        if not set(r) <= p.idx.keys():
            return None
        return sum(float(z) * y[p.idx[k]] for k, z in r.items())

    pairs = set()
    for n, *_ in [*s.base, *s.invs]:
        tag = n[0]
        if tag in ("mix", "tr_mix", "klself_mix", "qmix", "qcouple"):
            pairs.add(tuple(n[:3]))
    added = []
    for tag, f, g in pairs:
        intervals = (
            [(F(0), F(1), None)]
            if tag != "qcouple"
            else [
                (a, b, side)
                for a, b in [(F(0), F(1, 2)), (F(1, 2), F(1))]
                for side in ("lo", "hi")
            ]
        )
        for a, b, side in intervals:

            def name(t):
                n = (tag, f, g, str(t))
                if side:
                    n += (str(max(0, 2 * t - 1) if side == "lo" else min(1, 2 * t)),)
                return n

            probes = [a + (b - a) * t / 4 for t in (1, 2, 3)]
            vals = [val(s.m.row(name(t), c, ab, general)) for t in probes]
            if any(v is None for v in vals):
                continue
            u, v, w = vals
            A = 8 * (u - 2 * v + w)
            B = 2 * (w - u) - A
            if A <= 0 or not 0 < -B < 2 * A:
                continue
            left, middle, right = [
                rational_dot(s.m.row(name(t), c, ab, general), p.idx, y) for t in probes
            ]
            quadratic = 8 * (left - 2 * middle + right)
            linear = 2 * (right - left) - quadratic
            t = priced_vertex(quadratic, linear, a, b)
            if t is None:
                continue
            n = name(t)
            r = s.m.row(n, c, ab, general)
            if val(r) < -1e-8:
                added.append((n, r))
    if added:
        s.base.extend(added)
    return len(added)


def post(args):
    d = json.loads(Path(args.output).read_text())
    ab = [tuple(map(F, a)) for a in d["curve"]]
    d["identities"] = [e for e in d["identities"] if e["mode"] in ("outer", "inner")]
    init = json.loads(Path(str(ROOT / "r2_weights.json")).read_text())
    c = round_up(F(d["identities"][0]["bound"]))
    known = {}
    general = c + 1
    for mode in ("gen", "one", "two", "kl", "symrec", "tworec", "klstep"):
        native = "kl" if mode == "klstep" else mode
        stage = [e for e in init["identities"] if e["mode"] == native]
        names = set()
        for e in stage:
            for n, w in e["weights"]:
                n = freeze(n)
                names.add(n[:-1] if n[0] in BRANCH else n)
        if mode == "kl":
            names = {n for n in names if not n[0].startswith("klself_")}
        if mode == "klstep":
            ordinary = [n for n in names if n[0] in ("match", "mix", "ensemble")]
            names.update(("klself_" + n[0], *n[1:]) for n in ordinary)
        for j in range(10 if mode in ("tworec", "symrec", "klstep") else 1):
            s = old.Search.empty(native)
            fields = dict(diagonal=str(c), general=str(general))
            if mode in ("symrec", "tworec"):
                s.m.reference_cap = round_up(known["one"])
                s.m.pair_cap = round_up(known["two"])
                fields.update(
                    reference_cap=str(s.m.reference_cap), pair_cap=str(s.m.pair_cap)
                )
            if mode == "klstep":
                s.m.kl_cap = round_up(known["kl"])
                fields["kl_cap"] = str(s.m.kl_cap)
            for n in sorted(names, key=repr):
                tag = n[0]
                if tag in BRANCH:
                    s.branch(n)
                elif tag in INVERSE and tag != "proxymatch":
                    s.inverse(n)
                else:
                    s.base.append((n, s.m.row(n, c, ab, general)))
            if args.price:
                for _ in range(2):
                    if not price_mixtures(s, c, ab, general, fields):
                        break
            tag = {"tworec": "twostep", "symrec": "symstep", "klstep": "klstep"}.get(
                mode
            )
            e = StaticSolver(s, c, ab, general).exact(
                s.m.primary(), tag + str(j) if tag else mode
            )
            e.update(fields)
            v = F(e["bound"])
            k = {"tworec": "two", "symrec": "one", "klstep": "kl"}.get(mode, mode)
            if k in known and v >= known[k] - F(1, 10**7):
                break
            print(e["id"], float(v), len(e["weights"]), flush=True)
            known[k] = v
            d["identities"].append(e)
            if mode == "gen":
                general = round_up(v)
            save(d, args.output)
    from r3_cert import conclusions

    res = conclusions({e["id"]: F(e["bound"]) for e in d["identities"]})
    d["reported"] = {k: str(F(int(v * 10**6) + 1, 10**6)) for k, v in res.items()}
    save(d, args.output)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", default="r3_profile_certified_input.json")
    ap.add_argument(
        "--menus", nargs="*", default=["r3_search_support.json", "r3_search_menu.json"]
    )
    ap.add_argument("--bootstrap-only", action="store_true")
    ap.add_argument("--output", default="r3_weights.json")
    ap.add_argument("--post", action="store_true")
    ap.add_argument("--price", action="store_true")
    a = ap.parse_args()
    if not a.post:
        certify(a)
    if not a.bootstrap_only:
        post(a)
