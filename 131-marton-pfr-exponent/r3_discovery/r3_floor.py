"""Find a rational feasible four-copy model at the comparison threshold."""

from r3_cert import *
from r1_cert import solve_exact
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import argparse


def floor(data, mode):
    trial = F(857363397, 200000000)
    ab = [tuple(map(F, a)) for a in data["curve"]]
    m, rows = four_copy_test(ab, trial, mode)
    keys = sorted(set().union(*(r.keys() for n, r in rows)))
    idx = {k: i for i, k in enumerate(keys)}

    def matrix(rs):
        ii = []
        jj = []
        v = []
        for i, r in enumerate(rs):
            for k, x in r.items():
                ii.append(i)
                jj.append(idx[k])
                v.append(float(x))
        return coo_matrix((v, (ii, jj)), shape=(len(rs), len(keys))).tocsr()

    r = [a for n, a in rows]
    A = matrix(r)
    norm = m.primary()
    for seed in range(10):
        rng = np.random.default_rng(seed)
        # Keep the inactive free coordinates bounded while seeking a vertex.
        res = linprog(
            rng.standard_normal(len(keys)),
            -A,
            np.zeros(len(r)),
            matrix([norm, goal]),
            [1, float(trial)],
            bounds=[(-100, 100)] * len(keys),
            method="highs-ds",
        )
        if not res.success:
            raise ValueError(res.message)
        for eps in (1e-10, 1e-8, 1e-7):
            rs = [(norm, F(1)), (goal, trial)]
            for k, x in zip(keys, res.x):
                if abs(abs(x) - 100) < eps:
                    rs.append(({k: 1}, F(100 if x > 0 else -100)))
            rs.extend((r[i], F(0)) for i in np.flatnonzero(abs(A @ res.x) < eps))
            eq = [({idx[k]: v for k, v in row.items()}, b) for row, b in rs]
            try:
                y, _ = solve_exact(eq, len(keys))
            except ValueError:
                continue
            val = dict(zip(keys, y))
            ev = lambda row: sum(z * val[k] for k, z in row.items())
            if ev(norm) == 1 and ev(goal) == trial and all(ev(row) >= 0 for row in r):
                return dict(
                    mode=mode,
                    trial=str(trial),
                    rows=len(rows),
                    values={str(k): str(v) for k, v in val.items()},
                )
    raise ValueError("recovery failed")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", default="r3_profile_certified_input.json")
    ap.add_argument("--output", default="r3_floor.json")
    a = ap.parse_args()
    d = json.load(open(a.data))
    r = []
    for mode in ("outer", "kl"):
        r.append(floor(d, mode))
        print(mode, r[-1]["rows"], flush=True)
    Path(a.output).write_text(json.dumps(r, separators=(",", ":")))
