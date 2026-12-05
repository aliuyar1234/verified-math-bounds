"""Evaluate every retained integer row on the jointly selected graph systems."""

from collections import Counter
from itertools import permutations, product
from random import Random
from r1_certificates import ids, masks, union, optimum_packings
from r1_stress import geometry, optima, blue_orbits
from r2_stress import book_systems
from r3_systems import alternate
from r4_systems import topdata
from r5_certificates import ROWS, BOUND
from r5_stress import audit, layers


def check(n, g, all_ties, ct):
    edges = geometry(n)[0]
    ts = tuple(t for t in masks(n) if t & g == t)
    nu, tau = optima(tuple(tuple(ids(t)) for t in ts))
    assert tau <= BOUND * nu
    first = list(book_systems(ts, g, edges, all_ties)[1])
    most = list(alternate(ts, g, edges, True, all_ties)[1])
    least = next(alternate(ts, g, edges, False, False)[1])
    fixed = topdata(first[0]) | dict(
        n=nu,
        t=tau,
        H=sum(len(b) == 4 for b in least),
        M=len(most[0]),
        o=sum(len(b) == 2 for b in most[0]),
        L=sum(len(b) == 4 for b in most[0]),
    )
    for mode, tops in [("B", most), ("C", first)]:
        for top in tops:
            vals = fixed.copy()
            if mode == "C":
                vals.update(topdata(top))
            marks = [b for b in top if len(b) == 4]
            blocks = list(map(union, marks))
            mult = [b for b in top if len(b) in (2, 3)]
            singles = [b[0] for b in top if len(b) == 1]
            for orientations in product(
                *(permutations(b) if all_ties else [b] for b in mult)
            ):
                backs = union(b[1] for b in orientations)
                blue = (
                    union(singles) | union(b[0] for b in orientations) | union(blocks)
                )
                red = g & ~blue
                keybest = (-1, -1, -1)
                candidates = []
                for faces in [()] if mode == "B" else product(*marks):
                    prefix = backs | union(faces)
                    graph = g & ~prefix
                    fam = tuple(t for t in ts if not t & prefix)
                    internal = {t for b in marks for t in b}
                    radix = len(ts) + 1
                    w = [
                        radix * radix * bool(t & red)
                        + radix
                        + int(mode == "B" and t in internal)
                        for t in fam
                    ]
                    for pp in optimum_packings(fam, True, w):
                        key = (
                            sum(bool(t & red) for t in pp),
                            len(pp),
                            sum(t in internal for t in pp) if mode == "B" else 0,
                        )
                        if key < keybest:
                            continue
                        if key > keybest:
                            keybest = key
                            candidates = []
                        candidates.append((faces, graph, fam, pp))
                for rec in layers(edges, red, candidates, all_ties):
                    p = audit(n, red, rec, ct, False)
                    v = vals | {mode + k: w for k, w in p.items()}
                    if mode == "C":
                        hits = [(union(rec[3]) & block).bit_count() for block in blocks]
                        v["y"] = sum(hits)
                        v.update({"k" + str(j): hits.count(j) for j in range(4)})
                    for key, row in ROWS.items():
                        if (
                            key.startswith(("B.", "C."))
                            and key[0] != mode
                            and key not in ("B.N", "B.top")
                        ):
                            continue
                        # Absent counts in a realized system are zero. Every named local suffix is initialized below.
                        for k in row:
                            if k not in v and k.startswith(mode):
                                assert k[1:] in KNOWN, k
                                v[k] = 0
                        lhs = sum(a * v[k] for k, a in row.items())
                        assert lhs <= 0, (key, n, g, lhs, v)
                        ct["row checks"] += 1
                    ct[mode + " systems"] += 1
    ct["graph representatives"] += 1


KNOWN = set(
    "m b c d f r rho v u h0 h1 h2 X A T J Z unc sx sa st hx ha ht hj jx ja jt jgood jlow xs xd xr rt rall ix ia it ij iunc ir missing".split()
)


def main():
    ct = Counter()
    for n in range(1, 7):
        total = 0
        for g, orbit in blue_orbits(n):
            total += orbit
            check(n, g, True, ct)
        assert total == 1 << len(geometry(n)[0])
        ct["labeled graphs"] += total
    print("Exhaustive", dict(sorted(ct.items())), flush=True)
    ct = Counter()
    rng = Random(1220505)
    for n in range(7, 11):
        for i in range(30):
            cutoff = rng.randrange(250, 551)
            g = sum(
                1 << j
                for j in range(len(geometry(n)[0]))
                if rng.randrange(1000) < cutoff
            )
            check(n, g, False, ct)
    print("Seeded orders 7 through 10", dict(sorted(ct.items())), flush=True)


if __name__ == "__main__":
    main()
