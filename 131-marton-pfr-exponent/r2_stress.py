"""Numerically evaluate every supported proof row on concrete laws."""

import argparse
import json
from collections import Counter
from functools import lru_cache
import numpy as np
from scipy.special import xlogy
from r2_cert import Diagram, F, ROOT, indices, space, supp, vectors, reduce
from r1_stress import law, entropy, conv, check_kl_state

TOL = 7e-8


class Raw(Diagram):
    """Use labelled raw experiments. Do not use the verifier's orbit reductions."""

    def __init__(self, mode):
        super().__init__(mode)
        if mode in ("symrec", "tworec"):
            self.transfer = Raw("kl")
            self.transfer.symbols = self.symbols
            self.transfer.H = self.H
            self.transfer.R = lambda f: self.Jref("X", f)

    def Jref(self, kind, f):
        return self.atom(("T" + kind, tuple(f[0]), f[1]))

    def atom(self, k):
        return self.var(k)

    def H(self, w):
        return self.atom(("H", tuple(w)))

    def U(self, w):
        return self.atom(("U", tuple(w)))

    def PH(self, w):
        return self.atom(("P", tuple(w)))

    def R(self, f):
        return self.atom(("J" if self.kl else "R", tuple(f[0]), f[1]))

    def RU(self, w, v):
        return self.atom(("RU", tuple(w), v))

    def PR(self, w, v):
        return self.atom(("RP", tuple(w), v))


def h(prob):
    prob = np.maximum(prob, 0.0)
    return -np.sum(xlogy(prob, prob), axis=1) / np.log(2)


def hb(t):
    return h(np.column_stack((1 - t, t)))


def bconv(a, b):
    return a + b - 2 * a * b


def fw(v):
    a = v.copy()
    k = 1
    while k < a.shape[1]:
        t = a.reshape(len(a), -1, 2 * k)
        left = t[:, :, :k].copy()
        t[:, :, :k] = left + t[:, :, k:]
        t[:, :, k:] = left - t[:, :, k:]
        k *= 2
    return np.maximum(a / a.shape[1], 0.0)


@lru_cache(maxsize=20000)
def code(rows):
    # This enumeration preserves the output order, with the output bit last.
    raw = vectors(rows)
    nx = np.array([sum(j % 2 == 0 for j in indices(v)) for v in raw])
    wt = np.array([v.bit_count() for v in raw])
    lo = np.array([v & 0xFFFF for v in raw], dtype=np.int64)
    sign = lo & 1
    return lo, wt, nx, wt - nx, wt - sign, sign


class Samples:
    def __init__(self, rng, n):
        def draw():
            shape = rng.choice([0.08, 0.3, 1.0, 2.0, 6.0], n)
            t = rng.beta(shape, shape)
            return np.where(rng.random(n) < 0.07, rng.choice([0.0, 0.5, 1.0], n), t)

        self.x = draw()
        self.y = draw()
        self.r = draw()
        self.c = draw()
        self.z0 = draw()
        self.z1 = draw()
        self.n = n

    def populations(self, mode, kind, rows):
        v, wt, nx, ny, nz, sgn = code(rows)
        col = lambda x: x[:, None]
        if mode != "inner":
            cases = [(self.x, self.y if mode in ("two", "gen", "tworec") else self.x)]
            if mode == "gen":
                cases.append((self.y, self.x))
            for p, q in cases:
                coeff = col(1 - 2 * p) ** nx * col(1 - 2 * q) ** ny
                yield 1 / len(cases), fw(coeff)
            return
        c = self.c[:, None]
        for flip in range(2 if kind in ("U", "P") else 1):
            t = self.z1 if not flip else 1 - self.z1
            if kind == "H":
                for p, weight in [(self.z0, 1 - self.c), (t, self.c)]:
                    yield weight, fw(col(1 - 2 * p) ** wt)
            elif kind == "U":
                coeff = (1 - c) * col(1 - 2 * self.z0) ** nz + c * (1 - 2 * sgn) * col(
                    1 - 2 * t
                ) ** nz
                yield 0.5, fw(coeff)
            else:
                coeff = np.ones((len(c), len(v)))
                for j in range((int(v.max(initial=0)).bit_length() + 1) // 2):
                    a = (v >> (2 * j)) & 1
                    b = (v >> (2 * j + 1)) & 1
                    coeff *= (1 - c) * col(1 - 2 * self.z0) ** b + c * (
                        1 - 2 * a
                    ) * col(1 - 2 * t) ** b
                yield 0.5, fw(coeff)

    def inputs(self, m):
        x, y, c, r = self.x, self.y, self.c, self.r
        hr = hb(r)
        if m.mode == "inner":
            t = (1 - c) * hb(self.z0) + c * hb(self.z1)
            sa = hb((1 - c) * self.z0 + c * self.z1)
            sb = hb((1 - c) * self.z0 + c * (1 - self.z1))
            sx = sa + sb - hb(c) - t
            sy = sa + sb - 2 * t
            base = (1 - c) * hb(bconv(r, self.z0)) + c * hb(bconv(r, self.z1))
        else:
            t = (hb(x) + hb(y)) / 2 if m.mode == "gen" else hb(x)
            base = (
                (hb(bconv(r, x)) + hb(bconv(r, y))) / 2
                if m.mode == "gen"
                else hb(bconv(r, x))
            )
            sx = sy = np.zeros_like(x)
        minimum = np.minimum(hr, 1 - hr)
        L = minimum - (2 * base - hr - t)
        if m.ref:
            hx = (hb(x) + hb(y)) / 2 if m.mode in ("two", "tworec") else hb(x)
            L = np.minimum(hx, 1 - hx)
        elif m.kl:
            L = np.minimum(-2 * np.log2(np.maximum(x, 1 - x)) - hb(x), 1 - hb(x))
        return t, base, {-1: L, -2: sx, -3: sy}

    def atom(self, m, key, norm, base):
        kind, w, *rest = key
        if kind in ("TX", "TY"):
            root = hb(self.x if kind == "TX" else self.y)
            post = sum(
                a * h(p) for a, p in self.populations(m.mode, "H", w + (rest[0],))
            ) - sum(a * h(p) for a, p in self.populations(m.mode, "H", w))
            return np.maximum(root - post, 0)
        if not rest:
            ans = sum(a * h(p) for a, p in self.populations(m.mode, kind, w))
            return ans if m.ref else ans - len(w) * norm
        v = rest[0]
        assert reduce(v, space(w))
        pop = {"R": "H", "RU": "U", "RP": "P", "J": "H"}[kind]
        val = np.zeros(self.n)
        for a, p in self.populations(m.mode, pop, w + (v,)):
            pairs = p.reshape(self.n, 2, -1)
            mass = pairs.sum(axis=1)
            post = np.divide(
                pairs[:, 1, :], mass, out=np.zeros_like(mass), where=mass > 1e-14
            )
            if kind == "J":
                lo = np.minimum(self.x, 1 - self.x)[:, None]
                z = np.clip(post, lo, 1 - lo)
                z = np.clip(z, 1e-15, 1 - 1e-15)
                stat = (
                    xlogy(post, post / z) + xlogy(1 - post, (1 - post) / (1 - z))
                ) / np.log(2)
            else:
                z = np.clip(bconv(self.r[:, None], post), 0, 1)
                stat = -(xlogy(z, z) + xlogy(1 - z, 1 - z)) / np.log(2)
            val += a * (mass * stat).sum(axis=1)
        return val if kind == "J" else 2 * (val - base)


@lru_cache(maxsize=4000)
def sparse_counts(rows, kind, typed):
    # Multiplicities of each output tuple for zero, one or two flipped inputs.
    # Pack both output-bit values next to the same set of conditioning labels.
    raw = tuple(v >> 1 if kind == "U" else v for v in rows)
    active = tuple(indices(supp(raw)))
    cols = [sum(1 << l for l, v in enumerate(raw) if v >> j & 1) for j in active]
    colors = [(j % 2 if typed else 0) for j in active]
    tables = [Counter() for _ in range(6)]
    tables[0][0] = 1
    for i, c in enumerate(cols):
        tables[1 + colors[i]][c] += 1
        for j in range(i):
            tables[3 + colors[i] + colors[j]][c ^ cols[j]] += 1
    offsets = [0]
    if kind == "U":
        mark = sum((v & 1) << l for l, v in enumerate(rows))
        parity = sum((v.bit_count() % 2) << l for l, v in enumerate(raw))
        offsets.extend([mark, mark ^ parity])
    last = 1 << (len(rows) - 1)
    low = sorted({(v ^ z) & (last - 1) for t in tables for v in t for z in offsets})
    index = {v: i for i, v in enumerate(low)}
    arrays = []
    for z in offsets:
        a = np.zeros((6, 2 * len(low)))
        for j, t in enumerate(tables):
            for v, num in t.items():
                u = v ^ z
                a[j, index[u & (last - 1)] + (len(low) if u & last else 0)] = num
        arrays.append(a)
    return colors.count(0), colors.count(1), arrays


class Rare(Samples):
    def __init__(self, rng, n):
        super().__init__(rng, n)
        self.x, self.y, self.z0, self.z1 = [
            rng.uniform(1e-7, 2e-6, n) for _ in range(4)
        ]

    def populations(self, mode, kind, rows):
        if len(rows) <= 8 or kind == "P":
            yield from super().populations(mode, kind, rows)
            return
        typed = mode in ("two", "tworec", "gen")
        nx, ny, arrays = sparse_counts(tuple(rows), kind, typed)

        def pmf(px, py, a):
            ox = px / (1 - px)
            oy = py / (1 - py)
            coeff = np.column_stack(
                (np.ones(self.n), ox, oy, ox * ox, ox * oy, oy * oy)
            )
            out = coeff @ a
            return out / out.sum(axis=1)[:, None]

        if mode != "inner":
            cases = [(self.x, self.y)]
            if mode == "gen":
                cases.append((self.y, self.x))
            for x, y in cases:
                yield 1 / len(cases), pmf(x, y, arrays[0])
        elif kind == "H":
            for t, p in [(1 - self.c, self.z0), (self.c, self.z1)]:
                yield t, pmf(p, p, arrays[0])
        else:
            p0 = pmf(self.z0, self.z0, arrays[0])
            for j in (1, 2):
                p1 = pmf(self.z1, self.z1, arrays[j])
                yield 0.5, (1 - self.c[:, None]) * p0 + self.c[:, None] * p1


def matrices(data):
    c = F(data["c"])
    ab = [tuple(map(F, a)) for a in data["curve"]]
    results = {}
    buckets = {}
    for e in data["identities"]:
        mode = e["mode"]
        if mode not in buckets:
            buckets[mode] = (Raw(mode), {})
        m, rows = buckets[mode]
        lic = (
            c
            if mode == "inner" or e["id"] == "outer"
            else F(
                e.get(
                    "trial", e.get("diagonal", results.get("refine", results["outer"]))
                )
            )
        )
        general = F(e.get("general", results.get("gen", lic + 1)))
        if mode in ("symrec", "tworec"):
            m.reference_cap = F(e["reference_cap"])
        if "pair_cap" in e:
            m.pair_cap = F(e["pair_cap"])
        if "kl_cap" in e:
            m.kl_cap = F(e["kl_cap"])
        for name, _ in e["weights"]:
            row = m.row(name, lic, ab, general)
            key = json.dumps(name), tuple(sorted(row.items()))
            rows[key] = row
        results[e["id"]] = F(e["bound"])
    out = []
    for mode, (m, rows) in buckets.items():
        keys = [-3, -2, -1] + list(m.symbols.values())
        idx = {z: i for i, z in enumerate(keys)}
        from scipy.sparse import coo_matrix

        data = []
        ii = []
        jj = []
        for i, row in enumerate(rows.values()):
            for k, v in row.items():
                ii.append(i)
                jj.append(idx[k])
                data.append(float(v))
        mat = coo_matrix((data, (ii, jj)), shape=(len(rows), len(keys))).tocsr()
        out.append((m, [k[0] for k in rows], mat))
    return out


class Linear:
    """Exact binary ranks for uniform affine laws. Supports arbitrary copy counts."""

    def __init__(self, x, y, r, pair):
        self.x = x
        self.y = y
        self.r = r
        self.c, self.shift, self.noise = pair

    def dimension(self, m, kind, w, flip=False, fresh=False):
        def transform(v):
            if m.mode != "inner":
                x, y = (self.y, self.x) if flip else (self.x, self.y)
                if m.mode not in ("gen", "two", "tworec"):
                    y = x
                return sum(1 << j for j in indices(v) if (x, y)[j % 2])
            if kind == "H":
                return v if self.noise else 0
            shift = self.shift ^ flip
            if kind == "U":
                z = v >> 1
                c = (v & 1) ^ ((z.bit_count() % 2) * shift)
                return ((z << 1) if self.noise else 0) | (c if self.c else 0)
            out = 0
            for j in range((v.bit_length() + 1) // 2):
                c, a = (v >> (2 * j)) & 1, (v >> (2 * j + 1)) & 1
                out |= (int(self.c and (c ^ (a * shift))) << (2 * j)) | (
                    int(self.noise and a) << (2 * j + 1)
                )
            return out

        z = [transform(v) for v in w]
        if fresh and self.r:
            z[-1] |= 1 << 200
        return len(space(tuple(z)))

    def values(self, m):
        if m.mode == "inner":
            h0 = self.noise
            u0 = (
                int(self.noise or (self.c and self.shift))
                + int(self.noise or (self.c and not self.shift))
            ) / 2
            x = 2 * u0 - self.c - self.noise
            s = 2 * u0 - 2 * self.noise
            base = int(self.noise or self.r)
        else:
            x = s = 0
            h0 = (self.x + self.y) / 2 if m.mode == "gen" else self.x
            base = (
                (int(self.x or self.r) + int(self.y or self.r)) / 2
                if m.mode == "gen"
                else int(self.x or self.r)
            )
        L = -(2 * base - self.r - h0)
        if m.ref:
            L = abs(self.x - self.y) / 2 if m.mode in ("two", "tworec") else 0
        if m.kl:
            L = 0
        out = [s, x, L]
        for kind, w, *rest in m.symbols:
            if kind == "proxy":
                out.append(0)
                continue
            if kind in ("TX", "TY"):
                hf = self.dimension(m, "H", w + (rest[0],)) - self.dimension(m, "H", w)
                out.append(max((self.x if kind == "TX" else self.y) - hf, 0))
                continue
            pop = {"R": "H", "RU": "U", "RP": "P", "J": "H"}.get(kind, kind)
            flips = (False, True) if m.mode == "gen" or pop in ("U", "P") else (False,)
            if not rest:
                z = sum(self.dimension(m, pop, w, flip) for flip in flips) / len(flips)
                out.append(z if m.ref else z - len(w) * h0)
            elif kind == "J":
                out.append(0)
            else:
                z = sum(
                    self.dimension(m, pop, w + (rest[0],), flip, True)
                    - self.dimension(m, pop, w, flip)
                    for flip in flips
                ) / len(flips)
                out.append(2 * (z - base))
        return out


def proxy_plan(m, names, mat, keys):
    lookup = {i for i, k in enumerate(keys) if isinstance(k, tuple) and k[0] == "proxy"}
    by = {}
    for i, tag in enumerate(names):
        if not tag.startswith('["proxycap"'):
            continue
        for j in mat.indices[mat.indptr[i] : mat.indptr[i + 1]]:
            if j in lookup:
                by.setdefault(j, []).append(i)
    return {j: mat[ii] for j, ii in by.items()}


def fill_proxy(vals, plan):
    for j, mat in plan.items():
        vals[j] = np.min(mat @ vals, axis=0)
    return vals


def affine_trials(models, rng, n):
    pairs = [(0, 0, 0), (0, 0, 1), (1, 0, 0), (1, 1, 0), (1, 0, 1)]
    for m, names, mat in models:
        gaps = []
        choices = (
            [(0, 0, r, p) for p in pairs for r in range(2)]
            if m.mode == "inner"
            else [
                (x, y, r, pairs[0])
                for x in range(2)
                for y in range(2)
                for r in range(2)
            ]
        )
        keys = [-3, -2, -1] + list(m.symbols)
        plan = proxy_plan(m, names, mat, keys)
        for params in choices:
            vals = fill_proxy(np.array(Linear(*params).values(m)), plan)
            gaps.append(mat @ vals)
        table = np.asarray(gaps)
        if table.min() < -TOL:
            raise ValueError(
                (
                    m.mode,
                    "affine",
                    names[np.unravel_index(table.argmin(), table.shape)[1]],
                    table.min(),
                )
            )
        for i in range(n):
            # Independent binary factors form a genuine law in ambient dimension 2..8.
            dim = 2 + i % 7
            g = table[rng.integers(len(choices), size=dim)].sum(axis=0)
            assert np.min(g) >= -TOL


def family_trials(rng, total):
    from r1_stress import kl_penalty4

    for i in range(total):
        m = 2 + i % 7
        p, _ = law(rng, m, i % 9)
        q, _ = law(rng, m, (i // 7) % 9)
        r, _ = law(rng, m, (i // 11) % 9)
        prob = rng.uniform(0.001, 0.999)
        mix = prob * p + (1 - prob) * q

        def phi(z):
            return 2 * entropy(conv(r, z))

        loss = entropy(mix) - prob * entropy(p) - (1 - prob) * entropy(q)
        change = phi(mix) - prob * phi(p) - (1 - prob) * phi(q)
        assert -TOL <= change <= 2 * loss + TOL
        pq = conv(p, q)
        for source in (p, q):
            change = phi(pq) - phi(source)
            assert -TOL <= change <= 2 * (entropy(pq) - entropy(source)) + TOL
        # Exact projection when A is an arbitrary subgroup (including in m=8).
        from r1_stress import vectors, random_basis

        b = random_basis(rng, m)[: rng.integers(1, m + 1)]
        mask = np.zeros(len(p))
        mask[vectors(b)] = 1 / (1 << len(b))

        def j(z):
            return entropy(conv(z, mask)) - entropy(z)

        assert j(pq) <= min(j(p), j(q)) + TOL
        dj = prob * j(p) + (1 - prob) * j(q) - j(mix)
        assert -TOL <= dj <= loss + TOL and abs(j(conv(p, mask))) < TOL
        # Drawn from all nonempty subsets of the four-element group, including triples.
        a = rng.integers(1, 16)
        mask4 = np.array([bool(a & (1 << k)) for k in range(4)])
        check_kl_state(rng, mask4)
        one = p[:4].copy() + 1e-10
        one /= one.sum()
        two = q[:4].copy() + 1e-10
        two /= two.sum()

        def j4(z):
            return kl_penalty4(z, mask4) - (entropy(z) - np.log2(mask4.sum())) / 2

        assert j4(conv(one, two)) <= min(j4(one), j4(two)) + TOL


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=3000)
    ap.add_argument("--ambient", type=int, default=2500)
    ap.add_argument("--rare", type=int, default=2048)
    ap.add_argument("--seed", type=int, default=13122026)
    ap.add_argument("--weights", default=str(ROOT / "r2_weights.json"))
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)
    models = matrices(json.loads(open(args.weights).read()))
    for m, names, _ in models:
        print(m.mode, len(names), "instantiated rows", flush=True)
    affine_trials(models, rng, args.trials)
    small = []
    for m, names, mat in models:
        keys = [-3, -2, -1] + list(m.symbols)
        valid = np.array(
            [True, True, True]
            + [k[0] == "proxy" or len(k[1]) + (len(k) > 2) <= 8 for k in m.symbols]
        )
        keep = np.asarray(abs(mat[:, ~valid]).sum(axis=1)).ravel() == 0
        accepted = [v for i, v in enumerate(names) if keep[i]]
        plan = proxy_plan(m, accepted, mat[keep], keys)
        for j, k in enumerate(keys):
            if isinstance(k, tuple) and k[0] == "proxy" and j not in plan:
                valid[j] = False
        keep = np.asarray(abs(mat[:, ~valid]).sum(axis=1)).ravel() == 0
        accepted = [v for i, v in enumerate(names) if keep[i]]
        block = mat[keep][:, valid].tocsr()
        plan = proxy_plan(m, accepted, block, [k for k, ok in zip(keys, valid) if ok])
        small.append((m, accepted, block, valid[3:], plan))
        print(
            m.mode,
            int(keep.sum()),
            "rows also tested on nonlinear Bernoulli laws",
            flush=True,
        )
    worst = 0.0
    for i in range(0, args.trials, 32):
        samples = Samples(rng, min(32, args.trials - i))
        for m, names, mat, use, plan in small:
            t, base, fixed = samples.inputs(m)
            vals = [fixed[k] for k in [-3, -2, -1]]
            vals.extend(
                np.zeros(samples.n)
                if key[0] == "proxy"
                else samples.atom(m, key, t, base)
                for key, ok in zip(m.symbols, use)
                if ok
            )
            gaps = mat @ fill_proxy(np.asarray(vals), plan)
            gap = float(np.min(gaps))
            if not np.all(np.isfinite(gaps)) or gap < -TOL:
                raise ValueError(
                    (
                        m.mode,
                        names[np.unravel_index(np.argmin(gaps), gaps.shape)[0]],
                        gap,
                    )
                )
            worst = min(worst, gap)
    for m, names, mat in models:
        plan = proxy_plan(m, names, mat, [-3, -2, -1] + list(m.symbols))
        for i in range(0, args.rare, 32):
            samples = Rare(rng, min(32, args.rare - i))
            t, base, fixed = samples.inputs(m)
            vals = [fixed[k] for k in [-3, -2, -1]]
            vals.extend(
                np.zeros(samples.n)
                if key[0] == "proxy"
                else samples.atom(m, key, t, base)
                for key in m.symbols
            )
            gaps = mat @ fill_proxy(np.asarray(vals), plan)
            if not np.all(np.isfinite(gaps)) or gaps.min() < -TOL:
                raise ValueError(
                    (
                        m.mode,
                        "sparse nonlinear",
                        names[np.unravel_index(gaps.argmin(), gaps.shape)[0]],
                        gaps.min(),
                    )
                )
            worst = min(worst, float(gaps.min()))
    family_trials(rng, args.ambient)
    print(
        f"{args.trials} affine product and {args.rare} sparse nonlinear experiments per certified row; nonlinear minimum slack {worst:.3g}; "
        f"{args.ambient} ambient tests across dimensions 2 through 8, seed {args.seed}."
    )


if __name__ == "__main__":
    main()
