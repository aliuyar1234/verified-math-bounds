"""Close the universal KL chain and test the terminal uniform-set comparison."""

from export import *


def stage_menu(names, extra_menus):
    prev = json.load(open(ROOT / "r3_weights.json"))
    menu = collect(
        prev,
        "kl",
        [
            HERE / "polar_kl.json",
            HERE / "polar_outer.json",
            HERE / "outer.json",
            HERE / "kl.json",
            *map(Path, extra_menus),
        ],
    )
    for n in map(freeze, names["kl"]):
        menu.add(n)
        if n[0] in ("match", "mix", "ensemble"):
            menu.add(("klself_" + n[0], *n[1:]))
    menu = {n for n in menu if n[0] != "klplus"}
    flags = set()
    for n in menu:
        if n[0] == "cyc":
            flags.add(flag(n[1], n[2]))
        if n[0] in ("match", "klupper", "klpos", "klflag", "klself_match"):
            flags.add(n[1])
    return menu, flags


def finish(a):
    d = json.load(open(a.input))
    out = d["identities"]
    k = json.load(open(a.profile))
    names = json.load(open(a.support))
    B = F(k["c"])
    d["kl_trial"] = str(B)
    d["kl_curve"] = k["curve"]
    base = [tuple(map(F, p)) for p in d["curve"]]
    kab = [tuple(map(F, p)) for p in k["curve"]]
    c = round_up(F(out[0]["bound"]))
    g = F(a.general)
    i = old.Search.empty("inner")
    for n in map(freeze, names["inner"]):
        register(i, n)
    p = StaticSolver(i, float(B), np.asarray(kab, float), float(g))
    for j, (aa, bb) in enumerate(kab):
        e = recover(p, lin((aa, xx), (bb, ss)), B, kab, g, "klbranch" + str(j), j)
        e["general"] = str(g)
        assert F(e["bound"]) < 1
        out.append(e)
        print(e["id"], float(F(e["bound"])), flush=True)
    menu, flags = stage_menu(names, a.menu)
    b = min(F(e["bound"]) for e in out if e["id"] in ["outer", "kl"])
    for j in [*range(a.steps), None]:
        trial = round_up(b, 10**8)
        sc = max(F(1), trial / B)
        ab = base + [(sc * x, sc * y) for x, y in kab]
        tag = "kluniform" if j is None else "klstep" + str(j)
        fields = dict(
            diagonal=str(c), general=str(g), kl_cap=str(trial), use_klcurve=True
        )
        ns = menu if j is not None else menu | {("klplus", f) for f in flags}
        if j is None:
            ctrl = solve_stage("kl", menu, c, ab, g, "klstep" + str(a.steps), fields)
            control_bound = F(ctrl["bound"])
            print("same-cap universal control", float(control_bound), flush=True)
            if control_bound < b:
                out.append(ctrl)
                b = control_bound
        e = solve_stage("kl", ns, c, ab, g, tag, fields)
        value = F(e["bound"])
        print(tag, float(value), len(e["weights"]), flush=True)
        if value < b or j is None:
            out.append(e)
            b = min(b, value)
        if j == 0 or j is None:
            res = conclusions({e["id"]: F(e["bound"]) for e in out})
            d["reported"] = {k: str(round_up(v, 10**6)) for k, v in res.items()}
            put(a.output, d)


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--profile", default=str(HERE / "klprofile.json"))
    a.add_argument("--support", default=str(HERE / "klsupport.json"))
    a.add_argument("--input", required=True)
    a.add_argument("--output", required=True)
    a.add_argument("--general", default="5.0881")
    a.add_argument("--steps", type=int, default=32)
    a.add_argument("--menu", nargs="*", default=[])
    finish(a.parse_args())
