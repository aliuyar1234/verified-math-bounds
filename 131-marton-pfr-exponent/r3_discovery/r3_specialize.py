"""Re-use a single cyclic KL family at every subsequent diagonal cap."""

from r3_finish import *
from r3_klcycle import menus
from r2_search import freeze
from r3_floor import floor


def main(args):
    d = json.load(open(args.base))
    ents = json.load(open(args.entropy))
    kl = json.load(open(args.kl))
    d["identities"].extend(ents + [e for e in kl if e["id"] != "kluniform"])
    fixed = json.load(open(args.profile))
    kb = round_up(F(fixed["c"]), 10**6)
    special = [tuple(round_up(F(v), 10**6) for v in a) for a in fixed["curve"]]
    d["kl_curve"] = [[str(a), str(b)] for a, b in special]
    d["kl_trial"] = str(kb)
    root = round_up(F(d["identities"][0]["bound"]))
    known_gen = round_up(F(next(e["bound"] for e in ents if e["id"] == "gen")))
    gen = max(F("5.0881"), known_gen)
    O, I = menus()
    p = StaticSolver(I, kb, special, gen)
    for j, (a, b) in enumerate(special):
        e = exact(p, lin((a, xx), (b, ss)), "klbranch" + str(j), j)
        assert F(e["bound"]) < 1
        e["general"] = str(gen)
        d["identities"].append(e)
        print(e["id"], float(F(e["bound"])), flush=True)
    names = set()
    for e in kl:
        for n, _ in e["weights"]:
            n = freeze(n)
            if n[0] == "klplus":
                continue
            if n[0].startswith("klself_"):
                n = (n[0][7:], *n[1:])
            names.add(n[:-1] if n[0] in BRANCH else n)
    names.update(n for n, r in O.base)
    names.update(n for n, *_ in O.invs)
    names.update(n for n, *_ in O.brs)
    basecurve = [tuple(map(F, a)) for a in d["curve"]]
    b = min(F(e["bound"]) for e in kl if e["id"] != "kluniform")
    start = 1 + max(int(e["id"][6:]) for e in kl if e["id"].startswith("klstep"))
    for j in [*range(start, start + 20), None]:
        trial = round_up(b, 10**8)
        sc = max(F(1), trial / kb)
        ab = basecurve + [(sc * x, sc * y) for x, y in special]
        s = old.Search.empty("kl")
        s.m.kl_cap = trial
        for n in sorted(names, key=repr):
            if n[0] in BRANCH:
                s.branch(n)
            elif n[0] in ("match", "mix", "ensemble"):
                key = ("klself_" + n[0], *n[1:])
                s.base.append((key, s.m.row(key, root, ab, gen)))
            elif n[0] in INVERSE:
                s.inverse(n)
            else:
                s.push(n)
        if j is None:
            for n in names:
                if n[0] in ("klpos", "klflag", "klupper", "match"):
                    s.push(("klplus", n[1]))
        e = exact(
            StaticSolver(s, root, ab, gen),
            s.m.primary(),
            "kluniform" if j is None else "klstep" + str(j),
        )
        val = F(e["bound"])
        print(e["id"], float(val), flush=True)
        if val >= b - (F(0) if j is None else F(1, 10**8)):
            continue
        e.update(
            kl_cap=str(trial), diagonal=str(root), general=str(gen), use_klcurve=True
        )
        if j is None and not any(n[0] == "klplus" for n, _ in e["weights"]):
            e["id"] = "klstep" + str(start + 20)
        d["identities"].append(e)
        b = val
    from r3_cert import conclusions

    res = conclusions({e["id"]: F(e["bound"]) for e in d["identities"]})
    d["reported"] = {k: str(F(int(v * 10**6) + 1, 10**6)) for k, v in res.items()}
    d["four_copy_rays"] = [floor(d, m) for m in ["outer", "kl"]]
    save(d, args.output)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", default="r3_bootstrap.json")
    ap.add_argument("--entropy", default="r3_proved_entropy.json")
    ap.add_argument("--kl", default="r3_proved_kl.json")
    ap.add_argument("--profile", default="r3_special_profile.json")
    ap.add_argument("--output", default="r3_weights.rebuilt.json")
    main(ap.parse_args())
