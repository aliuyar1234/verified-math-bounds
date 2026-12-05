"""Integer-checked lower bounds obtained from separately solved joint SDPs."""

from fractions import Fraction as F
from itertools import combinations
from math import lcm
from r2_algebra import prove_int_pd, require


def components(row):
    n = row["n"]
    m = n + 1
    require(type(n) is int and 2 <= n <= 1000, "joint dimension")
    lag = [F(0)] * m
    di = [F(0)] * m
    H2 = F(0)
    Z = F(0)
    norm = F(0)
    const = F(0)
    cuts = []
    affine = [F(0)] * m
    zlo, zhi = map(F, row.get("zbox", ["0", "1"]))
    require(0 <= zlo < zhi <= 1, "z branch")
    C2 = F(0)
    C1 = F(0)
    q = [F(x, 10**10) for x in row.get("harmonic", [0] * m)]
    require(len(q) == m and q == q[::-1], "even harmonic weights")
    clo, chi = map(F, row.get("cbox", ["0", "1"]))
    require(0 <= clo < chi <= 1, "harmonic branch")
    tv = sum(abs(a - b) for a, b in zip(q, q[1:]))

    scale = row["scale"]
    require(type(scale) is int and scale > 0, "joint scale")
    h = F(row["hmax"])
    require(0 <= h <= 1, "absolute first moment")
    for tag, num in row["terms"]:
        require(type(num) is int and num > 0, "nonpositive multiplier")
        w = F(num, scale)
        t, *args = tag
        if t in ("cap", "pos", "diag", "s"):
            require(
                len(args) == 1 and type(args[0]) is int and 0 <= args[0] <= n, "index"
            )
            j = args[0]
            if t == "cap":
                lag[j] += w
                norm += w * (F(1, 2) if j == n else 1)
            elif t == "pos":
                lag[j] -= w
            elif t == "diag":
                di[j] += w
                const -= w * (F(1, 3) if j in (0, n) else 1)
            else:
                require(j > 0, "small-lag domain")
                lag[0] -= 3 * w
                lag[j] += w / j
        elif t == "t":
            require(
                len(args) == 2
                and all(type(k) is int and k > 0 for k in args)
                and sum(args) <= n,
                "triangle",
            )
            i, j = args
            lag[i] -= w
            lag[j] -= w
            lag[i + j] += w
        elif t in ("v", "v0"):
            require(not args, "variance tag")
            # The diagnostic uses z in [0,1] and E H^2 <= hmax^2 + c z/n^2.
            c = (zlo + zhi) / 3 if t == "v" else F(405286, 10**6)
            if t == "v":
                const += w * zlo * zhi / (3 * n)

            if t == "v0":
                require(c * F(314159, 100000) ** 2 >= 4, "Bessel rational upper")
            const -= n * w * h * h
            H2 += n * w
            Z -= w * c / n
        elif t in ("zlo", "zhi"):
            require(not args, "z tag")
            if t == "zlo":
                Z -= w
                const += w * zlo
            else:
                Z += w
                const -= w * zhi
        elif t in ("clo", "chi", "cvar"):
            require(not args and "harmonic" in row, "harmonic tag")
            if t == "clo":
                C1 -= w
                const += w * clo
            elif t == "chi":
                C1 += w
                const -= w * chi
            else:
                C1 -= w * (clo + chi)
                C2 += w
                const += w * (clo * chi - tv**2 / 12)
        elif t == "rlt":
            i, j, a, b = args
            require(
                type(i) is int
                and type(j) is int
                and 0 < i < j < n
                and a in (-1, 1)
                and b in (-1, 1),
                "RLT row",
            )
            const -= w
            affine[i] -= w * a
            affine[j] -= w * b
            cuts.append(([i, j], [a, b], w))
        elif t == "cut":
            ids, b = args
            require(
                2 <= len(ids) == len(b) <= 12
                and len(set(ids)) == len(ids)
                and all(type(i) is int and 0 < i < n for i in ids),
                "cut indices",
            )
            require(
                all(type(s) is int and 0 < abs(s) <= 10 for s in b), "cut coefficients"
            )
            cost = F(sum(s * s for s in b) - (sum(b) % 2), 2)
            const -= w * cost
            cuts.append((ids, b, w))
        else:
            raise ValueError("unknown joint row")
    require(norm > 0, "cap normalization")
    const += Z
    qcoef = -Z / n
    for j, w in enumerate(lag):
        k = F(n) - F(1, 3) if j == 0 else F(1, 6) if j == n else F(n - j)
        const += w * k / (2 * n)
    coeff = [-w / (4 * n) for w in lag]
    coeff[0] *= 2
    wh = [F(-2 * (2 * j + 1 - n), n * n) for j in range(m)]
    A = [
        [coeff[abs(i - j)] + H2 * wh[i] * wh[j] + C2 * q[i] * q[j] for j in range(m)]
        for i in range(m)
    ]
    for i in range(m):
        A[i][i] += di[i] + qcoef
    A[0][n] += qcoef
    A[n][0] += qcoef
    for ids, b, w in cuts:
        for i, j in combinations(range(len(b)), 2):
            u, v = ids[i], ids[j]
            z = w * b[i] * b[j] / 2
            A[u][v] -= z
            A[v][u] -= z
    M = [[(A[i][j] + A[n - i][n - j]) / 2 for j in range(m)] for i in range(m)]
    return (
        const,
        norm,
        M,
        [(affine[i] + affine[n - i]) / 2 + C1 * q[i] for i in range(m)],
    )


def lower(row):
    const, norm, A, b = components(row)
    n = len(A) - 1
    eps = F(row["eps"])
    require(eps >= 0, "PSD repair")
    P = [
        [
            A[i][j] - A[i][n] - A[n][j] + A[n][n] + eps * (1 + int(i == j))
            for j in range(n)
        ]
        for i in range(n)
    ]
    if any(b):
        t = F(row["constant_floor"])
        v = [(b[i] - b[n]) / 2 for i in range(n)]
        P = [[const - t + eps] + v] + [[u] + r for u, r in zip(v, P)]
        const = t - eps
    den = lcm(*(x.denominator for r in P for x in r))
    prove_int_pd([[x.numerator * (den // x.denominator) for x in r] for r in P], den)
    return (const - eps * (n - F(1, 3))) / norm


def propose(trial):
    # This function is called by the optional experiment builder only.
    import numpy as np
    from scipy.linalg import helmert

    n = trial["n"]
    scale = 10**14

    terms = [
        [tag, max(0, round(w * scale))]
        for tag, w in zip(trial["names"], trial["weights"], strict=True)
    ]
    left = scale - sum(
        F(num, 2 if tag[1] == n else 1) for tag, num in terms if tag[0] == "cap"
    )
    terms.append([["cap", n // 4], max(0, int(left))])
    row = dict(
        n=n,
        scale=scale,
        hmax=str(trial["hmax"]),
        terms=[[tag, k] for tag, k in terms if k > 0],
    )
    row["zbox"] = [str(x) for x in trial["zbox"]]
    if "c" in trial["mode"]:
        row["cbox"] = [str(x) for x in trial["cbox"]]
        row["harmonic"] = (
            np.rint((-np.cos(2 * np.pi * np.arange(n + 1) / n) / n) * 10**10)
            .astype(int)
            .tolist()
        )
    const, norm, A, b = components(row)
    B = helmert(n + 1, full=False)
    H = B @ np.array(A, dtype=float) @ B.T
    if any(b):
        tf = F(round(trial["t"] * float(norm) * 10**14), 10**14)
        row["constant_floor"] = str(tf)
        off = B @ np.array(b, dtype=float) / 2
        H = np.block(
            [[np.array([[float(const - tf)]]), off[None, :]], [off[:, None], H]]
        )
    val = np.linalg.eigvalsh(H)[0]
    row["eps"] = str(F(max(1, int(np.ceil((-val + 2e-13) * 10**15))), 10**15))
    return row


if __name__ == "__main__":
    from time import monotonic_ns

    started = monotonic_ns()
    import argparse, json, gzip
    from pathlib import Path

    p = argparse.ArgumentParser()
    p.add_argument("--build", type=Path, nargs="+")
    p.add_argument(
        "--file", type=Path, default=Path(__file__).with_name("r2_ablation.json.gz")
    )
    a = p.parse_args()
    if a.build:
        rows = [
            (f.stem.split("_ab_")[-1], propose(json.loads(f.read_text())))
            for f in a.build
        ]
        a.file.write_bytes(
            gzip.compress(json.dumps(rows, separators=(",", ":")).encode(), mtime=0)
        )
    else:
        rows = json.loads(gzip.decompress(a.file.read_bytes()))
    tags = dict(rows)
    for group, axis, count in [("cb", "cbox", 5), ("zb", "zbox", 3)]:
        if group + "0" not in tags:
            continue
        family = [tags[group + str(i)] for i in range(count)]
        left = F(0)
        first = family[0]
        for r in family:
            lo, hi = map(F, r[axis])
            require(
                lo == left < hi and r["hmax"] == first["hmax"] and r["n"] == first["n"],
                "branch cover",
            )
            if axis == "cbox":
                require(
                    r["harmonic"] == first["harmonic"]
                    and list(map(F, r["zbox"])) == [0, 1],
                    "fixed physical harmonic",
                )
                w = list(map(abs, r["harmonic"]))
                require(
                    F(sum(w), 10**10) - F(w[0] + w[-1], 2 * 10**10) <= 1,
                    "harmonic normalization",
                )
            left = hi
        require(left == 1, "complete branch cover")
    for name, row in rows:
        L = lower(row)
        print(
            name,
            "grid",
            row["n"],
            "certified floor",
            L.numerator * 10**15 // L.denominator,
            "/ 10^15",
            flush=True,
        )

    print("Elapsed", (monotonic_ns() - started) // 1_000_000, "ms", flush=True)
