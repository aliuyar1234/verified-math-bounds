"""Extend an exact certificate with transfers found in the typed posterior search."""
from argparse import ArgumentParser
from kl_exact import F, build, conclusions, dirs, load, np, pack, put, readmenus, recover, round_up, simplemenus, StaticSolver


def finish(args):
    data = load(args.input)
    entries = data["identities"]
    values = {e["id"]: F(e["bound"]) for e in entries}
    curve = dirs(data)
    diagonal = round_up(values["outer"], 10**6)
    general = round_up(min(values["genboot"], values["gen"]), 10**6)
    original = simplemenus()
    menus = {mode: original[mode] | readmenus(mode, args.menu)
             for mode in ("symrec", "tworec")}
    one = 2 * conclusions(values)["one"]
    two = conclusions(values)["two"]
    index = max(int(tag[7:]) for tag in values if tag.startswith("symstep")) + 1
    terminal = entries.pop()
    assert terminal["id"] == "kluniform"
    for step in range(index, index + args.steps):
        for mode, prefix in (("symrec", "symstep"), ("tworec", "twostep")):
            ref, pair = round_up(one, 10**6), round_up(two, 10**6)
            search = build(mode, menus[mode], diagonal, curve, general, ref, pair)
            lp = StaticSolver(search, float(diagonal), np.asarray(curve, float), float(general))
            entry = recover(lp, search.m.primary(), diagonal, curve, general, prefix + str(step))
            entry.update(diagonal=str(diagonal), general=str(general),
                         reference_cap=str(ref), pair_cap=str(pair))
            value = F(entry["bound"])
            if value < (one if mode == "symrec" else two):
                entries.append(entry)
                values[entry["id"]] = value
                if mode == "symrec":
                    one = value
                else:
                    two = value
                print(entry["id"], float(value), flush=True)
    entries.append(terminal)
    data["reported"] = {name: str(round_up(value, 10**7))
                        for name, value in conclusions(values).items()}
    pack(data)
    put(args.output, data)


if __name__ == "__main__":
    parser = ArgumentParser()
    for key in ("input", "output"):
        parser.add_argument("--" + key, required=True)
    parser.add_argument("--steps", type=int, default=5)
    parser.add_argument("--menu", nargs="+", required=True)
    finish(parser.parse_args())
