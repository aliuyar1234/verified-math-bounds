"""Recover exact comparison identities on numerical supports and run finite transfers."""

from bootstrap import *
from r3_finish import exact as fallback_exact
from r1_cert import recover_dual
from r4_cert import conclusions


def put(path, data):
    path = Path(path)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, separators=(",", ":")))
    tmp.replace(path)


def recover(p, norm, c, ab, gen, tag, target=None):
    _, _, sol = p.solve(norm)
    for eps in (1e-8, 1e-10, 1e-12, 0):
        names = [
            p.rows[p.active[i]][0]
            for i, z in enumerate(sol.row_dual[: -p.extra])
            if z < -eps
        ]
        rows = [(n, p.s.m.row(n, c, ab, gen)) for n in names]
        try:
            bound, ws = recover_dual(rows, norm, list(range(len(rows))))
        except (ValueError, AssertionError):
            continue
        return dict(
            id=tag,
            mode=p.s.mode,
            bound=str(bound),
            target=target,
            weights=[(n, str(w)) for n, w in ws],
        )
    return fallback_exact(StaticSolver(p.s, c, ab, gen), norm, tag, target)


def solve_stage(mode, names, c, curve, gen, tag, fields, s=None):
    s = s or old.Search.empty(mode)
    for k in ("kl_cap", "reference_cap", "pair_cap"):
        if k in fields:
            setattr(s.m, k, F(fields[k]))
    for n in sorted(names, key=repr):
        if n[0] in BRANCH:
            s.branch(n)
        elif n[0] in INVERSE and n[0] != "proxymatch":
            s.inverse(n)
        elif n[0].startswith(("klself_", "tr_", "q", "proxymatch")):
            s.base.append((n, s.m.row(n, c, curve, gen)))
        else:
            s.push(n)
    p = StaticSolver(s, float(c), np.asarray(curve, float), float(gen))
    e = recover(p, s.m.primary(), c, curve, gen, tag)
    e.update(fields)
    return e


def boot(a):
    d = json.load(open(a.profile))
    c = F(d["c"])
    ab = [tuple(map(F, p)) for p in d["curve"]]
    names = json.load(open(a.support))
    d["identities"] = []
    for mode in ("outer", "inner"):
        s = old.Search.empty(mode)
        for n in map(freeze, names[mode]):
            register(s, n)
        p = StaticSolver(s, float(c), np.asarray(ab, float))
        for j, t in enumerate(ab if mode == "inner" else [None]):
            norm = lin((t[0], xx), (t[1], ss)) if t else s.m.primary()
            e = recover(
                p,
                norm,
                c,
                ab,
                c + 1,
                "branch" + str(j) if t else "outer",
                j if t else None,
            )
            assert F(e["bound"]) < (1 if t else c)
            d["identities"].append(e)
            print(e["id"], float(F(e["bound"])), flush=True)
    put(a.output, d)


def post(a):
    d = json.load(open(a.input))
    prev = json.load(open(ROOT / "r3_weights.json"))
    curve = [tuple(map(F, p)) for p in d["curve"]]
    out = d["identities"]
    c = round_up(F(out[0]["bound"]))
    known = {}
    gen = c + 1
    allmenus = [
        HERE / "outer.json",
        HERE / "kl.json",
        HERE / "kernels.json",
        *map(Path, a.menu),
    ]

    def emit(e, kind):
        nonlocal gen
        v = F(e["bound"])
        print(e["id"], float(v), "rows", len(e["weights"]), flush=True)
        if kind in known and v >= known[kind] - F(1, 10**8):
            return False
        known[kind] = v
        out.append(e)
        if kind == "gen":
            gen = round_up(v)
        return True

    def namesfor(mode):
        names = get_menu(prev, mode, [])
        if mode == "kl":
            names = collect(prev, mode, allmenus)
            names.discard(("klplus",))
            names = {n for n in names if n[0] != "klplus"}
        if mode in ("one", "symrec", "kl"):
            for path in allmenus:
                for n in map(freeze, json.load(open(path)).get("outer", [])):
                    if n[0] in (
                        "sub",
                        "minor",
                        "column_gain",
                        "cyc",
                        "mix",
                        "match",
                        "general",
                        "ensemble",
                    ):
                        names.add(n)
                    if mode == "symrec" and n[0] in (
                        "cond",
                        "revcond",
                        "conv",
                        "revconv",
                        "bridge",
                        "match",
                        "mix",
                        "ensemble",
                        "general",
                    ):
                        names.add(("tr_" + n[0], *n[1:]))
        return names

    menus = {
        mode: namesfor(mode) for mode in ("gen", "one", "two", "kl", "symrec", "tworec")
    }
    for path in a.menu:
        for mode, ns in json.load(open(path)).items():
            if mode in menus:
                menus[mode].update(map(freeze, ns))

    def stage(mode, tag, kind, extra=None, usecurve=curve):
        fields = dict(diagonal=str(c), general=str(gen))
        fields.update(extra or {})
        names = menus[mode]
        if mode == "kl" and "kl_cap" not in fields:
            names = {n for n in names if not n[0].startswith("klself_")}
        e = solve_stage(mode, names, c, usecurve, gen, tag, fields)
        return emit(e, kind)

    for i in range(19):
        if not stage("gen", "gen" if i == 0 else "genstep" + str(i), "gen"):
            break
    for mode in ("one", "two", "kl"):
        stage(mode, mode, mode)
    for j in range(24):
        changed = False
        for mode, prefix, kind in [
            ("symrec", "symstep", "one"),
            ("tworec", "twostep", "two"),
        ]:
            fields = dict(
                reference_cap=str(round_up(known["one"])),
                pair_cap=str(round_up(known["two"])),
            )
            changed |= stage(mode, prefix + str(j), kind, fields)
        if not changed:
            break
    put(a.output, d)
    return d


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--profile")
    a.add_argument("--support")
    a.add_argument("--output", required=True)
    a.add_argument("--post", action="store_true")
    a.add_argument("--input")
    a.add_argument("--menu", nargs="*", default=[])
    a = a.parse_args()
    post(a) if a.post else boot(a)
