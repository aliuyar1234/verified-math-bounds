"""Reoptimize the certified post-bootstrap objectives at the new common coefficients."""

from r3_finish import *
from r2_search import freeze
from itertools import combinations


def prepare_kl(s, names):
    fs = {}

    def add(f):
        f = compress(f)
        w, v = f
        k = code_key(space(tuple(t << 1 for t in w) + ((v << 1 | 1),)), s.m.special)
        fs[k] = f

    for n in list(names):
        if n[0] == "cyc":
            add((n[1], n[2]))
        if n[0] in ("match", "mix", "conv", "revconv", "bridge", "general"):
            for f in n[1:3]:
                add(f)
        if n[0] in ("cond", "revcond"):
            add((n[1], n[2]))
            add((n[3], n[2] ^ n[4]))
    for f in list(fs.values()):
        w, v = f
        size = (supp(w) | v).bit_length()
        names.add(("klpos", f))
        names.add(("match", f, f))
        # Change the representative in its conditioning coset; seek fresh
        # input coordinates after revealing one further form.
        choices = {w}
        axes = [1 << i for i in range(size + 1)]
        if size <= 5:
            cuts = range(1, 1 << (size + 1))
        else:
            cuts = (
                axes
                + [v ^ k for k in axes]
                + [v ^ k ^ h for k, h in combinations(axes[:8], 2)]
            )
        for t in cuts:
            z = join(w, t)
            if reduce(v, z):
                choices.add(z)
        for t in vectors(w) if len(w) <= 4 else (0, *w):
            names.add(("klupper", f, v ^ t))
        for z in choices:
            for t in vectors(z) if len(z) <= 4 else (0, *z):
                for j in indices(v ^ t):
                    names.add(("klflag", f, z, j, t))
    return list(fs.values())


def ensemble_rows(s, fs, c, ab, gen, tag="ensemble"):
    from scipy.optimize import minimize

    p = StaticSolver(s, c, ab, gen)
    _, _, sol = p.solve(s.m.primary())
    y = sol.col_value

    def val(r):
        if any(k not in p.idx for k in r):
            return float("nan")
        return sum(float(v) * y[p.idx[k]] for k, v in r.items())

    # Only use cliques whose cross-distances are priced in the current solution.
    cap = s.m.kl_cap if tag.startswith("klself_") else c
    h = np.array([val(s.m.cost(f)) for f in fs])
    n = len(fs)
    ds = np.full((n, n), np.nan)
    for i, f in enumerate(fs):
        off = (supp(f[0]) | f[1]).bit_length()
        for j, g in enumerate(fs[: i + 1]):
            ds[i, j] = ds[j, i] = val(s.m.distance(f, shifted(g, off)))
    out = []
    for i in range(n):
        group = [i]
        candidates = sorted(
            (j for j in range(n) if j != i and np.isfinite(ds[i, j])),
            key=lambda j: float(cap) * ds[i, j] + h[j],
        )
        for j in candidates:
            if len(group) >= 8:
                break
            if (
                np.isfinite(h[j])
                and np.isfinite(ds[j, j])
                and all(np.isfinite(ds[j, k]) for k in group)
            ):
                group.append(j)
        if len(group) < 3 or not np.isfinite(ds[i, i]) or not np.isfinite(h[i]):
            continue
        d = float(cap) * ds[np.ix_(group, group)]
        z = h[group]
        f = lambda t: t @ d @ t + t @ z
        res = minimize(
            f,
            np.ones(len(group)) / len(group),
            jac=lambda t: 2 * d @ t + z,
            bounds=[(0, 1)] * len(group),
            constraints=[
                dict(
                    type="eq", fun=lambda t: t.sum() - 1, jac=lambda t: np.ones(len(t))
                )
            ],
            method="SLSQP",
            options={"ftol": 1e-10},
        )
        if not res.success or res.fun >= y[p.idx[-1]] - 1e-7:
            continue
        num = np.maximum(0, (res.x * 1000).round().astype(int))
        num[np.argmax(num)] += 1000 - num.sum()
        ns = tuple((fs[k], str(F(int(r), 1000))) for k, r in zip(group, num) if r > 0)
        if ns:
            out.append((tag, ns))
    return list(dict.fromkeys(out))


def solve_modes(a):
    d = json.loads(Path(a.data).read_text())
    init = json.loads(Path(str(ROOT / "r2_weights.json")).read_text())
    ab = [tuple(map(F, a)) for a in d["curve"]]
    c = round_up(F(d["identities"][0]["bound"]))
    known = {
        e["id"]: F(e["bound"])
        for e in d["identities"]
        if e["id"] in ("gen", "one", "two", "kl")
    }
    if a.licensed_gen:
        gen_entries = json.loads(Path(a.licensed_gen).read_text())
        known["gen"] = F(next(e["bound"] for e in gen_entries if e["id"] == "gen"))
    extra = []
    base_data = init["identities"] + d["identities"]
    pool = json.loads(Path(a.menu).read_text())

    def edit(mode, tag, kind):
        s = old.Search.empty(mode)
        gen = round_up(known["gen"]) if kind != "gen" else c + 1
        names = set()
        fields = dict(diagonal=str(c), general=str(gen))
        for e in base_data + extra:
            if e["mode"] != mode:
                continue
            for n, w in e["weights"]:
                n = freeze(n)
                if n[0] == "klplus" and tag != "kluniform":
                    continue
                names.add(n[:-1] if n[0] in BRANCH else n)
        if mode in ("one", "gen", "two"):
            source = "outer" if mode == "one" else "gen"
            g = (
                pool.get(source, [])
                if mode == "one"
                else old.stored_names(str(ROOT / "r2_weights.json"), "gen")
            )
            for n in map(freeze, g):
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
        if mode in ("tworec", "symrec"):
            s.m.reference_cap = round_up(known["one"])
            s.m.pair_cap = round_up(known["two"])
            fields.update(
                reference_cap=str(s.m.reference_cap), pair_cap=str(s.m.pair_cap)
            )
            for n in map(
                freeze,
                pool["outer"]
                if mode == "symrec"
                else old.stored_names(str(ROOT / "r2_weights.json"), "gen"),
            ):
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
        fs = []
        if mode == "kl":
            for n in list(names):
                if n[0].startswith("klself_"):
                    names.remove(n)
                    names.add((n[0][7:], *n[1:]))
            for n in map(freeze, pool["outer"] + pool.get("kl", [])):
                names.add(("klupper", *n[1:]) if n[0] == "direct" else n)
            fs = prepare_kl(s, names)
            if tag != "kl":
                s.m.kl_cap = round_up(min(c, known["kl"]))
                fields["kl_cap"] = str(s.m.kl_cap)
                names.update(
                    ("klself_" + n[0], *n[1:])
                    for n in list(names)
                    if n[0] in ("match", "mix", "ensemble")
                )
            if tag == "kluniform":
                names.update(("klplus", f) for f in fs)
        for n in sorted(names, key=repr):
            if n[0] in BRANCH:
                s.branch(n)
            elif n[0] in INVERSE and n[0] != "proxymatch":
                s.inverse(n)
            else:
                s.push(n) if n[0] not in (
                    "tr_match",
                    "tr_mix",
                    "tr_ensemble",
                    "tr_general",
                    "proxymatch",
                    "qcouple",
                    "qmix",
                    "qmatch",
                    "qpair",
                    "klself_match",
                    "klself_mix",
                    "klself_ensemble",
                ) else s.base.append((n, s.m.row(n, c, ab, gen)))
        for _ in range(2):
            if not price_mixtures(s, c, ab, gen, fields):
                break
        if fs:
            usefs = sorted(fs, key=lambda f: ((supp(f[0]) | f[1]).bit_count(), f))[:40]
            for n in ensemble_rows(
                s, usefs, c, ab, gen, "ensemble" if tag == "kl" else "klself_ensemble"
            ):
                s.base.append((n, s.m.row(n, c, ab, gen)))
        e = exact(StaticSolver(s, c, ab, gen), s.m.primary(), tag)
        e.update(fields)
        v = F(e["bound"])
        print(tag, float(v), len(e["weights"]), flush=True)
        if tag == kind or v < known[kind] - F(1, 10**7):
            known[kind] = v
            extra.append(e)
            save(extra, a.output)
            return True
        return False

    if a.kl:
        edit("kl", "kl", "kl")
        for j in range(12):
            if not edit("kl", "klstep" + str(j), "kl"):
                break
        edit("kl", "kluniform", "kl")
    else:
        for mode in ("gen", "one", "two"):
            edit(mode, mode, mode)
        for j in range(14):
            s = edit("symrec", "symstep" + str(j), "one")
            t = edit("tworec", "twostep" + str(j), "two")
            if not s and not t:
                break


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--kl", action="store_true")
    ap.add_argument("--licensed-gen")
    ap.add_argument("--data", default="r3_weights.json")
    ap.add_argument("--menu", default="r3_search_menu.json")
    ap.add_argument("--output", required=True)
    solve_modes(ap.parse_args())
