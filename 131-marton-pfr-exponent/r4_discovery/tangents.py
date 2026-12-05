"""Measure gaps between the certified cyclic envelope and new supporting lines."""

from bootstrap import *


def main():
    prof = json.load(open(HERE / "latest.json"))
    c = F(prof["c"])
    ab = [tuple(map(F, t)) for t in prof["curve"]]
    s = old.Search.empty("inner")
    for n in map(freeze, json.load(open(HERE / "latest_support.json"))["inner"]):
        register(s, n)
    for n in map(freeze, json.load(open(HERE / "polar_inner.json"))["inner"]):
        register(s, n)
    p = StaticSolver(s, float(c), np.asarray(ab, float))
    dirs = np.unique(
        np.r_[
            np.linspace(0.025, 0.975, 27),
            [0.00005, 0.0005, 0.002, 0.01, 0.98, 0.99, 0.995, 0.999, 0.9998, 0.99998],
        ]
    )
    domain = np.column_stack([dirs, 1 - dirs])
    original = (domain @ np.asarray(ab, float).T).min(axis=1)
    pool = []
    chosen = set()
    for t in dirs:
        v, (aa, bb), sol = p.solve(float(t), 1 - float(t))
        if aa <= 0 or bb <= 0:
            continue
        pool.append([aa * 1.000065, bb * 1.000065])
        for i, z in enumerate(sol.row_dual[: -p.extra]):
            if z >= -1e-10:
                continue
            n = p.rows[p.active[i]][0]
            chosen.add(n[:-1] if n[0] in BRANCH else n)
    candidate = np.array(pool)
    envelope = original.copy()
    selected = []
    for _ in range(10):
        vv = domain @ candidate.T
        gains = np.maximum(0, (envelope[:, None] - vv) / original[:, None])
        j = gains.max(axis=0).argmax()
        gap = gains[:, j].max()
        if gap < 0.00012:
            break
        print("relative gain", gap, "new point", candidate[j], flush=True)
        selected.append(candidate[j])
        envelope = np.minimum(envelope, vv[:, j])
    up = lambda v: str(F(ceil(v * 10**7), 10**7))
    (HERE / "tangent_seed.json").write_text(
        json.dumps(
            {
                "c": str(c),
                "curve": prof["curve"] + [[up(a), up(b)] for a, b in selected],
            }
        )
    )
    (HERE / "tangent_menu.json").write_text(
        json.dumps({"inner": sorted(chosen, key=repr)}, separators=(",", ":"))
    )


if __name__ == "__main__":
    main()
