"""Enumerate GL(3,2) orbits of positive multiplicities on all seven columns."""

from functools import lru_cache
from itertools import permutations
from search import *
from bootstrap import get_menu


def permutations_of_columns():
    group = set()
    for a, b, c in permutations(range(1, 8), 3):
        if c == a ^ b:
            continue
        images = tuple(
            ((a if i & 1 else 0) ^ (b if i & 2 else 0) ^ (c if i & 4 else 0)) - 1
            for i in range(1, 8)
        )
        group.add(images)
    assert len(group) == 168
    return tuple(sorted(group))


GROUP = permutations_of_columns()


@lru_cache(None)
def patterns(labels):
    reps = []
    seen = set()
    for pattern in sorted(set(permutations(labels))):
        if pattern in seen:
            continue
        reps.append(pattern)
        seen.update(tuple(pattern[i] for i in perm) for perm in GROUP)
    return reps


def ordered_parts(slots, budget, lower=1, prefix=()):
    if not slots:
        yield prefix
        return
    for v in range(lower, budget // slots + 1):
        yield from ordered_parts(slots - 1, budget - v, v, prefix + (v,))


def orbits(maximum):
    for weights in ordered_parts(7, maximum):
        values = sorted(set(weights))
        labels = tuple(values.index(w) for w in weights)
        for rep in patterns(labels):
            yield tuple(values[i] for i in rep)


def burnside(maximum):
    total = 0
    for perm in GROUP:
        left = set(range(7))
        cycles = []
        while left:
            k = next(iter(left))
            length = 0
            while k in left:
                left.remove(k)
                k = perm[k]
                length += 1
            cycles.append(length)
        counts = [1] + [0] * (maximum - 7)
        for length in cycles:
            for j in range(length, len(counts)):
                counts[j] += counts[j - length]
        total += sum(counts)
    q, r = divmod(total, len(GROUP))
    assert r == 0
    return q


def main(a):
    reps = list(orbits(a.maximum))
    assert len(reps) == burnside(a.maximum)
    print(
        "positive seven-type GL(3,2) orbits",
        len(reps),
        "maximum",
        a.maximum,
        flush=True,
    )
    if a.sample is None and a.batch is None:
        return
    data = json.load(open(HERE / "latest.json"))
    c = F(data["c"])
    ab = [tuple(map(F, p)) for p in data["curve"]]
    s = old.Search.empty("outer")
    for n in map(freeze, json.load(open(HERE / "latest_support.json"))["outer"]):
        register(s, n)
    selected = (
        [reps[i] for i in np.linspace(0, len(reps) - 1, a.sample).round().astype(int)]
        if a.sample is not None
        else reps[a.batch * a.batch_size : (a.batch + 1) * a.batch_size]
    )
    for sizes in selected:
        kernels(s, sizes)
    sel = np.unique(np.linspace(0, len(ab) - 1, 12).round().astype(int))
    p = StaticSolver(s, float(c), np.asarray([ab[i] for i in sel], float))
    val, _, sol = p.solve(s.m.primary())
    chosen = set()
    for i, z in enumerate(sol.row_dual[: -p.extra]):
        if z >= -1e-10:
            continue
        n = p.rows[p.active[i]][0]
        chosen.add(n[:-1] if n[0] in BRANCH else n)
    print("sample", len(selected), "fixed", val, "support", len(chosen), flush=True)
    if a.output:
        (HERE / a.output).write_text(
            json.dumps({"outer": sorted(chosen, key=repr)}, separators=(",", ":"))
        )


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--maximum", type=int, default=36)
    a.add_argument("--sample", type=int)
    a.add_argument("--batch", type=int)
    a.add_argument("--batch-size", type=int, default=48)
    a.add_argument("--output")
    main(a.parse_args())
