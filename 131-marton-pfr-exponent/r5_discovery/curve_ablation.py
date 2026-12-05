"""Compare curve and geometry changes while keeping all scalar trial caps fixed."""
from base import BRANCH, F, R, StaticSolver, build, dirs, freeze, load, np


def geometry(data, mode):
    rows = set()
    for entry in data["identities"]:
        if entry["mode"] != mode:
            continue
        for raw, _ in entry["weights"]:
            name = freeze(raw)
            if name[0] == "klplus":
                continue
            rows.add(name[:-1] if name[0] in BRANCH else name)
    return rows


def one_step(mode, names, curve):
    c, g = F("4.030735"), F("4.532")
    search = build(mode, names, c, curve, g, F("5.045494"), F("5.374637"), F(4))
    lp = StaticSolver(search, float(c), np.asarray(curve, float), float(g))
    value, _, _ = lp.solve(search.m.primary())
    return value / 2 if mode == "symrec" else value


if __name__ == "__main__":
    old, new = (load(R / f"r{i}_weights.json") for i in (4, 5))
    curves = {"R4": dirs(old), "R5": dirs(new)}
    for mode in ("outer", "symrec", "tworec"):
        for generation, data in (("R4", old), ("R5", new)):
            rows = geometry(data, mode)
            for label, curve in curves.items():
                print(mode, generation + "-rows", label + "-curve",
                      one_step(mode, rows, curve), flush=True)
    rows = geometry(new, "kl")
    scale = max(F(1), F(4)/F(new["kl_trial"]))
    special = [(scale*F(a), scale*F(b)) for a,b in new["kl_curve"]]
    for label, curve in curves.items():
        print("kl R5-rows", label + "-common", one_step("kl", rows, curve), flush=True)
    print("kl R5-rows R5-common-plus-KL", one_step("kl", rows, curves["R5"]+special), flush=True)
