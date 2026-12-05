"""Enumerate the complete four-leaf quotient lattices of selected product channels."""

from separate import *
from polar import parity, star
from r3_lift import local


def main(a):
    prev = json.load(open(ROOT / "r3_weights.json"))
    prof = json.load(open(a.profile))
    ab = [tuple(map(F, p)) for p in prof["curve"]]
    c = F(prof["c"])
    s = old.Search.empty(a.mode)
    mode = s.mode
    gen = F("4.69") if mode == "kl" else c + 1
    data = json.load(open(a.support))
    ns = list(map(freeze, data[mode]))
    for n in ns:
        register(s, n)
    for path in [
        HERE / "separated_outer.json",
        HERE / "separated_kl.json",
        HERE / "fibring_outer.json",
        HERE / "fibring_kl.json",
    ]:
        for n in map(freeze, json.load(open(path)).get(mode, [])):
            if n[0].startswith("klself_"):
                n = (n[0][7:], *n[1:])
            register(s, n)
    p = StaticSolver(s, float(c), np.asarray(ab, float), float(gen))
    _, _, sol = p.solve(s.m.primary())
    fs = {}
    weights = Counter()
    for i, z in enumerate(sol.row_dual[: -p.extra]):
        if z >= -1e-10:
            continue
        n = p.rows[p.active[i]][0]
        if n[0] != "match":
            continue
        f = compress(n[1])
        w, v = f
        if widths(f) > 12:
            continue
        k = code_key(space(tuple(t << 1 for t in w) + ((v << 1 | 1),)), s.m.special)
        fs[k] = f
        weights[k] -= z
    top = [fs[k] for k, n in weights.most_common(a.leaves)]
    atoms = [parity(1), parity(2), star(2), star(3), parity(3)]
    choices = set()
    for f in top:
        for g in [*atoms, *top[:3]]:
            for q in [
                (f, f, g, g),
                (f, f, f, g),
                (f, g, g, g),
                (f, atoms[0], g, atoms[1]),
                (f, atoms[1], g, atoms[2]),
            ]:
                if sum(map(widths, q)) <= 36:
                    choices.add(q)
    print("patterns", len(choices), "leaves", len(top), flush=True)
    for j, seq in enumerate(sorted(choices)):
        local(s, list(seq))
        if j % 50 == 0:
            print(j, len(s.base), len(s.brs), flush=True)
    print("geoms", len(s.base), len(s.invs), len(s.brs), flush=True)
    sel = np.unique(np.linspace(0, len(ab) - 1, a.sources).round().astype(int))
    sub = [ab[i] for i in sel]
    p = StaticSolver(s, float(c), np.asarray(sub, float), float(gen))
    val, _, sol = p.solve(s.m.primary())
    chosen = set()
    for i, z in enumerate(sol.row_dual[: -p.extra]):
        if z >= -1e-10:
            continue
        n = p.rows[p.active[i]][0]
        chosen.add(n[:-1] if n[0] in BRANCH else n)
    print("fixed", val, len(chosen), flush=True)
    (HERE / a.output).write_text(
        json.dumps({mode: sorted(chosen, key=repr)}, separators=(",", ":"))
    )


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--mode", default="kl")
    a.add_argument("--profile", default=str(HERE / "kl_improved.json"))
    a.add_argument("--support", default=str(HERE / "kl_improved_support.json"))
    a.add_argument("--output", required=True)
    a.add_argument("--sources", type=int, default=10)
    a.add_argument("--leaves", type=int, default=5)
    main(a.parse_args())
