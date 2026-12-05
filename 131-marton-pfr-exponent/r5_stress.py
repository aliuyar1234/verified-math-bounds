"""Numerically evaluate every supported proof row on concrete laws."""

import argparse
import json
from collections import Counter
from functools import lru_cache
import numpy as np
from scipy.special import xlogy
from r5_cert import (
    Diagram,
    F,
    ROOT,
    indices,
    space,
    supp,
    vectors,
    reduce,
    orth,
    remap,
    code_key,
    flag,
)


def entropy(p):
    p = np.asarray(p)
    pos = p[p > 0]
    return -float(pos @ np.log2(pos))


def kl(p, q):
    ix = p > 0
    if np.any(q[ix] <= 0):
        return np.inf
    return float(np.sum(p[ix] * np.log2(p[ix] / q[ix])))


def fwht(x):
    a = x.copy()
    w = 1
    while w < len(a):
        b = a.reshape(-1, 2 * w)
        lhs = b[:, :w].copy()
        b[:, :w] = lhs + b[:, w:]
        b[:, w:] = lhs - b[:, w:]
        w *= 2
    return a


def conv(p, q):
    t = fwht(fwht(p) * fwht(q)) / len(p)
    return np.maximum(t, 0) / np.maximum(t, 0).sum()


def random_basis(rng, m):
    if m == 1:
        return [1]
    b = [1 << i for i in range(m)]
    for _ in range(4 * m):
        i, j = rng.choice(m, 2, replace=False)
        b[i] ^= b[j]
    return b


def array_vectors(b):
    xs = [0]
    for v in b:
        xs += [x ^ v for x in xs]
    return np.array(xs, dtype=int)


def law(rng, m, kind):
    n = 2**m
    xs = np.arange(n)
    b = random_basis(rng, m)
    k = rng.integers(0, m + 1)
    sub = array_vectors(b[:k])
    t = int(rng.integers(n))
    noise = 10 ** rng.uniform(-8, -0.5)
    if kind == 0:  # an exact or perturbed affine subspace
        p = np.zeros(n)
        p[t ^ sub] = 1 / len(sub)
        p = (1 - noise) * p + noise / n
    elif kind == 1:  # a Hamming ball in a random linear basis
        idx = array_vectors(b)
        radius = int(rng.integers(m + 1))
        p = np.zeros(n)
        p[t ^ idx] = np.array([j.bit_count() <= radius for j in range(n)], dtype=float)
    elif kind == 2:  # two unequal subspace components
        p = np.zeros(n)
        p[sub ^ t] = 1 / len(sub)
        sub2 = array_vectors(random_basis(rng, m)[: rng.integers(0, m + 1)])
        np.add.at(p, sub2 ^ int(rng.integers(n)), rng.random() / len(sub2))
    elif kind == 3:
        p = (1 + rng.permutation(n)) ** (-rng.uniform(0.5, 5))
    elif kind == 4:
        p = rng.gamma(rng.uniform(0.09, 3), size=n)
    elif kind == 5:
        p = (rng.random(n) < rng.uniform(0.02, 0.95)).astype(float)
        p[t] = 1
    elif kind == 6:
        p = np.ones(n)
        p[t] += n / noise
    elif kind == 7:
        p = np.zeros(n)
        p[t ^ sub] = 1
    else:
        rates = rng.uniform(0.001, 0.499, size=m)
        p0 = np.prod(
            [np.where((xs >> i) & 1, r, 1 - r) for i, r in enumerate(rates)], axis=0
        )
        p = np.zeros(n)
        p[array_vectors(b) ^ t] = p0
    return p / p.sum(), b


def kl_penalty4(p, mask):
    """I-projection on convolution with U_A for all nonempty A in F_2^2."""
    n = len(p)
    size = int(mask.sum())
    h = entropy(p)
    if size == 1:
        j = 0.0
    elif size == n:
        j = np.log2(n) - h
    elif size == 2:
        u = mask.astype(float) / size
        j = entropy(conv(p, u)) - h
    elif np.count_nonzero(p) <= 3:
        j = np.log2(3) - h
    else:
        # The four translates of a three-point set span {q: q_i <= 1/3}.
        active = np.ones(n, dtype=bool)
        q = np.zeros(n)
        budget = 1.0
        while active.any():
            q[active] = budget * p[active] / p[active].sum()
            hot = active & (q > 1 / 3)
            if not hot.any():
                break
            q[hot] = 1 / 3
            budget -= hot.sum() / 3
            active[hot] = False
        j = kl(p, q)
    return j + (h - np.log2(size)) / 2


def check_kl_state(rng, mask):
    """Enumerate all input triples for the finite four-element reference."""
    x = np.indices((4, 4, 4)).reshape(3, -1)
    weights = np.prod(mask[x], axis=0).astype(float)
    weights /= weights.sum()
    v = int(rng.integers(1, 8))
    larger = ()
    for r in rng.permutation(np.arange(1, 8)):
        trial = space(larger + (int(r),))
        if reduce(v, trial) and rng.random() < 0.35:
            larger = trial
    w = space(tuple(r for r in larger if rng.random() < 0.5))
    u = v ^ int(rng.choice(vectors(larger)))
    pivot = int(rng.choice(list(indices(u))))
    k = space(tuple(r for r in vectors(larger) if not (r >> pivot & 1)))

    def values(rows):
        result = np.zeros(x.shape[1], dtype=int)
        for r in rows:
            result = 4 * result + np.bitwise_xor.reduce(x[list(indices(r))], axis=0)
        return result

    def H(rows):
        return entropy(np.bincount(values(rows), weights=weights))

    hv = H(w + (v,)) - H(w)
    info = H(k + (u,)) - H(k) - H(larger + (u,)) + H(larger)
    labels, outputs = values(w), values((v,))
    cost = 0.0
    for j in np.unique(labels):
        pick = labels == j
        z = np.bincount(outputs[pick], weights=weights[pick], minlength=4)
        if z.sum():
            cost += z.sum() * kl_penalty4(z / z.sum(), mask)
    assert 2 * cost <= hv - np.log2(mask.sum()) + 2 * info + TOL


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

    def proxy(self, kind, f):
        w, v = flag(*f)
        enc = space(tuple(a << 1 for a in w) + ((v << 1 | 1),))
        return self.var(("proxy", kind, code_key(enc, self.special)))

    def atom(self, k):
        return self.var(k)

    def H(self, w):
        return self.atom(("H", tuple(w)))

    def U(self, w):
        return self.atom(("U", tuple(w)))

    def cluster_entropy(self,w):
        return self.atom(("cluster", tuple(w)))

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
        for flip in range(2 if kind in ("U", "P","cluster") else 1):
            t = self.z1 if not flip else 1 - self.z1
            if kind == "H":
                for p, weight in [(self.z0, 1 - self.c), (t, self.c)]:
                    yield weight, fw(col(1 - 2 * p) ** wt)
            elif kind == "U":
                coeff = (1 - c) * col(1 - 2 * self.z0) ** nz + c * (1 - 2 * sgn) * col(
                    1 - 2 * t
                ) ** nz
                yield 0.5, fw(coeff)
            elif kind == "cluster":
                coeff = np.ones((len(c),len(v)))
                for j in range(2):
                    raw = (v >> (3*j)) & 7
                    degree = ((raw>>1)&1) + (raw>>2)
                    coeff *= (1-c)*col(1-2*self.z0)**degree + c*(1-2*(raw&1))*col(1-2*t)**degree
                yield 0.5,fw(coeff)
            else:
                coeff = np.ones((len(c), len(v)))
                for j in range((int(v.max(initial=0)).bit_length() + 1) // 2):
                    a = (v >> (2 * j)) & 1
                    b = (v >> (2 * j + 1)) & 1
                    coeff *= (1 - c) * col(1 - 2 * self.z0) ** b + c * (
                        1 - 2 * a
                    ) * col(1 - 2 * t) ** b
                yield 0.5, fw(coeff)

    def cross_entropy(self, probabilities, reference):
        """H(post) + KL(post || the convex hull of shifts of the reference)."""
        lo = np.minimum(reference, 1 - reference)
        z = np.clip(np.clip(probabilities, lo, 1 - lo), 1e-15, 1 - 1e-15)
        return -(xlogy(probabilities, z) + xlogy(1 - probabilities, 1 - z)) / np.log(2)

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
        if getattr(m, "kl_inner", False):
            base = (1 - c) * self.cross_entropy(self.z0, r) + c * self.cross_entropy(
                self.z1, r
            )
            minimum = np.minimum(-2 * np.log2(np.maximum(r, 1 - r)) - hr, 1 - hr)
            L = minimum - (2 * base - t - hr)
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
            elif getattr(m, "kl_inner", False):
                stat = self.cross_entropy(post, self.r[:, None])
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
    kab = [tuple(map(F, a)) for a in data.get("kl_curve", [])]
    kb = F(data.get("kl_trial", 1))
    results = {}
    buckets = {}
    for e in data["identities"]:
        mode = e["mode"]
        special = e["id"].startswith("klbranch")
        bucket = "kl-inner" if special else mode
        if bucket not in buckets:
            buckets[bucket] = (Raw(mode), {})
            buckets[bucket][0].kl_inner = special
        m, rows = buckets[bucket]
        lic = (
            c
            if mode == "inner" or e["id"] in ("outer","genboot")
            else F(
                e.get(
                    "trial", e.get("diagonal", results.get("refine", results["outer"]))
                )
            )
        )
        row_curve = kab if special else ab
        if special:
            lic = kb
        if e.get("use_klcurve"):
            scale = max(F(1), F(e["kl_cap"]) / kb)
            row_curve = ab + [(scale * a, scale * b) for a, b in kab]
        general = F(e.get("general", results.get("gen", lic + 1)))
        if mode in ("symrec", "tworec"):
            m.reference_cap = F(e["reference_cap"])
        if "pair_cap" in e:
            m.pair_cap = F(e["pair_cap"])
        if "kl_cap" in e:
            m.kl_cap = F(e["kl_cap"])
        for name, _ in e["weights"]:
            if name[0] == "klplus":
                assert e["id"] == "kluniform"
                continue  # These rows have a separate uniform-set experiment.
            row = m.row(name, lic, row_curve, general)
            key = json.dumps(name), tuple(sorted(row.items()))
            rows[key] = row
        results[e["id"]] = F(e["bound"])
    # Exercise the new families even if the exact optimizer chose a different row.
    controls = {
        "outer": [
            ("direct", ((3,), 1), 2),
            ("shearer", (3,), (4,8,16)),
            ("triangle", ((),1), ((3,),1), ((),3)),
            ("noise_gain", ((3,),1), ((),1), ((),3)),
            ("series_gain", ((3,),1), ((),1), ((),3)),
            ("channel_loss", (3,), 1, (), 0, ((12,),4)),
            ("lift_ineq", ((3,),1), ("minor",(5,6),3)),
            ("minor", (5, 6), 3),
            ("column_gain", (9, 14), "delete", 5, 1),
            ("column_gain", (10, 5), "contract", 4, 0),
        ],
        "inner": [
            ("ushearer", (), (2,4,7)),
            ("cluster_sub", (16,2,1), (32,17,2)),
            ("usub_multi", ((2,), (5,), (8,))),
            ("uminfo", (2, 5, 8)),
            ("uinfo", (14,), ((2,), (12,))),
        ],
        "kl": [("klupper", ((3,), 1), 2)],
        "gen": [("fiberpos", ((), 1), (3,))],
        "tworec": [("qensemble", ((((),1),"1/3","2/3"),(((),2),"1/3","0"),(((3,),1),"1/3","1/3")))],
    }
    for mode, entries in controls.items():
        m, rows = buckets[mode]
        for name in entries:
            row = m.row(name, F(0), [])
            key = json.dumps(name), tuple(sorted(row.items()))
            rows[key] = row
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
            if kind == "cluster":
                for j in range(2):
                    val = (v >> (3*j)) & 7
                    noise = val >> 1
                    label = (val & 1) ^ ((noise.bit_count()%2)*shift)
                    out |= ((label if self.c else 0) | ((noise << 1) if self.noise else 0)) << (3*j)
                return out
            for j in range((v.bit_length() + 1) // 2):
                c, a = (v >> (2 * j)) & 1, (v >> (2 * j + 1)) & 1
                out |= (int(self.c and (c ^ (a * shift))) << (2 * j)) | (
                    int(self.noise and a) << (2 * j + 1)
                )
            return out

        z = [transform(v) for v in w]
        if fresh and self.r:
            z[-1] |= 1 << max(300, max((v.bit_length() for v in z), default=0))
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
            flips = (False, True) if m.mode == "gen" or pop in ("U", "P","cluster") else (False,)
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
    return {j: mat[by[j]] if j in by else None for j in lookup}


def fill_proxy(vals, plan):
    for j, mat in plan.items():
        vals[j] = 1.0 if mat is None else np.min(mat @ vals, axis=0)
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

        b = random_basis(rng, m)[: rng.integers(1, m + 1)]
        mask = np.zeros(len(p))
        mask[array_vectors(b)] = 1 / (1 << len(b))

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


def uniform_trials(data, rng, count):
    flags = {
        (tuple(n[1][0]), n[1][1])
        for e in data["identities"]
        for n, _ in e["weights"]
        if n[0] == "klplus"
    }
    certified = len(flags)
    for count_ in (4, 12, 31):
        flags.add((space(tuple(1 ^ (1 << j) for j in range(1, count_))), 1))
    for w, v in flags:
        active = tuple(indices(supp(w) | v))
        w = space(tuple(remap(t, active) for t in w))
        v = remap(v, active)
        kernel = orth(w, len(active))
        assert len(kernel) <= 6, (
            "Use a separate exact posterior enumerator for this flag."
        )
        shifts = vectors(kernel)
        toggles = np.array(
            [
                [(lo >> j & 1) + 2 * (hi >> j & 1) for j in range(len(active))]
                for lo in shifts
                for hi in shifts
            ]
        )
        out = list(indices(v))
        for i in range(count):
            bits = 1 + i % 15
            mask = np.array([bool(bits >> u & 1) for u in range(4)])
            x = rng.choice(np.flatnonzero(mask), len(active))
            fibre = x ^ toggles
            fibre = fibre[np.all(mask[fibre], axis=1)]
            values = np.bitwise_xor.reduce(fibre[:, out], axis=1)
            p = np.bincount(values, minlength=4) / len(values)
            hdiff = entropy(p) - np.log2(mask.sum())
            assert kl_penalty4(p, mask) + hdiff / 2 >= -TOL
    print(
        certified,
        "certified uniform-only rows;",
        len(flags),
        "including controls on",
        count,
        "exact sampled posteriors each.",
        flush=True,
    )


def quotient_trials(rng, count):
    for i in range(count):
        dim = 2 + i % 6
        size = 1 << dim
        mask = rng.random(size) < rng.uniform(0.03, 0.95)
        mask[rng.integers(size)] = True
        A = np.flatnonzero(mask)
        v = 1 << int(rng.integers(dim + 1))
        counts = np.bincount(A // v, minlength=size // v)
        nz = np.flatnonzero(counts)
        Q = counts / len(A)
        U = (counts > 0) / len(nz)
        n, q = np.log2(len(nz)), entropy(Q)
        k = np.log2(len(np.unique((A[:, None] ^ A).ravel())) / len(A))
        assert entropy(conv(Q, U)) - (q + n) / 2 <= k - (n - q) / 2 + TOL
        masses = [np.isin(np.arange(v) + j * v, A) for j in nz]
        largest = max(masses, key=np.sum)
        B = largest / largest.sum()
        dbar = np.mean(
            [
                entropy(conv(B, f / f.sum()))
                - (np.log2(largest.sum()) + np.log2(f.sum())) / 2
                for f in masses
            ]
        )
        D1 = np.log2(len(A) / largest.sum())
        reverse = np.mean(-np.log2(Q[nz])) - n
        assert dbar <= k - (n - D1 - reverse) / 2 + TOL
    print(count, "quotient and fibre comparisons on random sets.", flush=True)


def folded_orbit_trials(rng, trials):
    """Compare equal verifier coordinates on independently enumerated distributions."""
    model = Diagram("inner")
    axes = np.indices((4, 4, 4, 4)).reshape(4, -1)
    group = np.arange(4)
    forms = [np.zeros(axes.shape[1], dtype=int)]
    forms.extend(
        np.bitwise_xor.reduce(axes[list(indices(v))], axis=0) for v in range(1, 16)
    )
    spaces = [()]
    for w in spaces:
        for v in range(1, 16):
            z = space(w + (v,))
            if len(z) <= 3 and z not in spaces:
                spaces.append(z)
    cases = []
    for w in spaces:
        labels = sum((forms[r] * 4**j for j, r in enumerate(w)), np.zeros_like(axes[0]))
        cases.append(("U", tuple(sorted(model.U(w).items())), len(w), labels))
        for v in range(1, 16):
            if reduce(v, w) == v:
                key = tuple(sorted(model.RU(w, v).items()))
                cases.append(("RU", key, len(w), 4 * labels + forms[v]))
    for _ in range(trials):
        prior = rng.dirichlet(np.ones(4))
        raw = rng.dirichlet(np.ones(4), size=4)
        post = (raw + raw[group[:, None], group[None, :] ^ group[:, None]]) / 2
        t = sum(q * entropy(z) for q, z in zip(prior, post))
        ref = rng.dirichlet(np.ones(4))
        conv_matrix = ref[group[:, None] ^ group[None, :]]
        baseline = sum(q * entropy(z @ conv_matrix) for q, z in zip(prior, post))
        mass = prior[axes[0]] * np.prod(post[axes[0], axes[1:]], axis=0)
        seen = {}
        for tag, key, rank, labels in cases:
            if tag == "U":
                value = entropy(np.bincount(labels, weights=mass)) - rank * t
            else:
                joint = np.bincount(
                    labels, weights=mass, minlength=4 ** (rank + 1)
                ).reshape(-1, 4)
                probs = joint.sum(axis=1)
                shifted = joint @ conv_matrix
                value = 2 * (entropy(shifted.ravel()) - entropy(probs) - baseline)
            previous = seen.setdefault((tag, key), value)
            assert abs(previous - value) < 1e-10, (tag, key, previous, value)
    print(
        trials,
        "full small-diagram checks of entropy and penalty identifications.",
        flush=True,
    )


def independent_flip_trials(rng, trials):
    """Check the new inner orbit on explicit, nonproduct laws of binary vectors."""
    group = np.arange(4)
    words = np.indices((4, 4, 4, 4)).reshape(4, -1)
    for _ in range(trials):
        prior = rng.dirichlet(np.ones(4))
        raw = rng.dirichlet(np.ones(4), size=4)
        post = (raw + raw[group[:, None], group[None, :] ^ group[:, None]]) / 2
        label = words[0]
        mass = prior[label] * np.prod(post[label, words[1:]], axis=0)
        mask = int(rng.integers(1, 8))
        transformed = words.copy()
        for j in indices(mask):
            transformed[j + 1] ^= label
        index = np.ravel_multi_index(tuple(transformed), (4,) * 4)
        assert np.max(np.abs(mass[index] - mass)) < 1e-14

        # Test the entropy terms of the long-product symmetrization without
        # assuming that the original law was invariant under a flip.
        shift = raw[group[:, None], group[None, :] ^ group[:, None]]
        A, B = prior @ raw, prior @ shift
        h0 = sum(p * entropy(q) for p, q in zip(prior, raw))
        joint = prior[:, None] * raw
        reflected = prior[:, None] * shift
        for n in (1, 2, 3):

            def power(law):
                output = np.array([1.0])
                for _ in range(n):
                    output = np.kron(output, law.ravel())
                return output

            ha = entropy((power(A) + power(B)) / 2)
            hj = entropy((power(joint) + power(reflected)) / 2)
            assert -TOL <= ha - n * (entropy(A) + entropy(B)) / 2 <= 1 + TOL
            assert -TOL <= hj - n * (entropy(prior) + h0) <= 1 + TOL
    print(trials, "independent-flip and product-entropy checks.", flush=True)


def exact_pair_checks():
    from fractions import Fraction
    from itertools import product, permutations
    from r5_cert import pair_key
    G=range(4)
    factors=[1,3,7,9]
    cond={}
    for c in G:
        raw=[1+((2*c+3*z+z*z)%11) for z in G]
        cond[c]=[Fraction(raw[z]+raw[z^c],2*sum(raw)) for z in G]
    def probability(state):
        result=Fraction(1)
        for c,x,y in state:
            result*=Fraction(factors[c],sum(factors))*cond[c][x]*cond[c][y]
        return result
    mass=Fraction(0)
    checked=0
    for v in product(G,repeat=6):
        state=(v[:3],v[3:]);p=probability(state);mass+=p
        for flips in range(16):
            target=tuple((c, x^(c if flips>>(2*j)&1 else 0), y^(c if flips>>(2*j+1)&1 else 0))
                         for j,(c,x,y) in enumerate(state))
            assert probability(target)==p
            checked+=1
    assert mass==1
    from r5_cert import cluster_key, cluster_permutations
    for w in [(16,2,1),(32,17,2),(48,12),(50,8,4)]:
        key=cluster_key(space(w))
        for table in cluster_permutations():
            assert cluster_key(space(tuple(table[r] for r in w)))==key
    for w,v in [((5,10),3),((18,9),36),((36,18),9)]:
        w=space(w); assert reduce(v,w)
        key=pair_key(w,v)
        for perm in permutations(range(3)):
            for mask in range(8):
                def mapped(row):
                    value=0
                    for j,i in enumerate(perm):
                        pair=(row>>(2*i))&3
                        value|=(pair^((pair>>1) if mask>>j&1 else 0))<<(2*j)
                    return value
                assert pair_key(space(tuple(mapped(t) for t in w)),mapped(v))==key
    print(f"{checked} exact masses for independent flips of four posteriors across two labels; paired flag orbits checked.",flush=True)


def channel_distribution_checks(rng, trials):
    # Enumerate the underlying four-element group directly, without Diagram or its orbit keys.
    from itertools import combinations
    from r5_cert import intersection
    G=np.arange(4)
    triples=np.indices((4,4,4)).reshape(3,-1)
    six=np.indices((4,)*6).reshape(6,-1)
    def obs(table, weights, rows):
        labels=np.zeros(table.shape[1],dtype=int)
        for row in rows:
            value=np.zeros(table.shape[1],dtype=int)
            for i in indices(row):
                value^=table[i]
            labels=4*labels+value
        return entropy(np.bincount(labels,weights=weights))
    def projected(p,v):
        if v==0:return entropy(p)
        if v==4:return 0.
        return entropy(np.bincount(np.minimum(G,G^v),weights=p))
    def dsub(p,v):
        return projected(p,v)+.5*((0 if v==0 else 2 if v==4 else 1)-entropy(p))
    for j in range(trials):
        laws=rng.dirichlet(np.full(4,[.15,.6,1.5][j%3]),size=9)
        f,g,h=laws[:3]
        weights=f[triples[0]]*g[triples[1]]*h[triples[2]]
        H=lambda *rs:obs(triples,weights,rs)
        assert H(3)+H(6)>=H(2)+H(7)-TOL
        assert H(3)+H(6)>=H(2)+H(5)-TOL
        # Both posterior series terms use G as the common output.
        hf=H(3,2)-H(3); hh=H(6,2)-H(6)
        assert hf+hh<=H(2)+H(3,6,2)-H(3,6)+TOL
        clean=H(1)+H(3)-H(1,3)
        noisy=H(5)+H(3)-H(5,3)
        assert clean>=noisy-TOL
        # Entropy of independent conditional inputs, averaged over both labels.
        post=np.array([f*g[G^v] for v in G]);mass=post.sum(axis=1);post/=mass[:,None]
        h0=sum(z*entropy(p) for z,p in zip(mass,post))
        psum=sum(za*zb*entropy(conv(pa,pb)) for za,pa in zip(mass,post) for zb,pb in zip(mass,post))
        assert psum>=h0-TOL
        # Test a substituted three-input minor after fixing all three independent labels.
        triple_labels=rng.choice(4,3,p=mass)
        fa,fb,fc=post[triple_labels]
        pp=fa[triples[0]]*fb[triples[1]]*fc[triples[2]]
        # W=(5,6), cut=(1,2): shortening produces 3 and projection produces 4.
        assert obs(triples,pp,(5,6))>=obs(triples,pp,(3,))+obs(triples,pp,(4,))-TOL
        root=laws[3];conditional=[]
        for c0 in G:
            prob=laws[4+c0];conditional.append((prob+prob[G^c0])*.5)
        conditional=np.asarray(conditional);A,B,C,D,E,F0=six
        mass6=root[A]*conditional[A,B]*conditional[A,C]*root[D]*conditional[D,E]*conditional[D,F0]
        u,v=(16,2,1),(32,17,2)
        assert obs(six,mass6,u)+obs(six,mass6,v)>=obs(six,mass6,intersection(space(u),space(v)))+obs(six,mass6,space(u+v))-TOL
        forms=(2,4,7)
        assert sum(obs(six,mass6,forms[:i]+forms[i+1:]) for i in range(3))>=2*obs(six,mass6,forms)-TOL
        # The subgroup minima and projection maxima for qensemble use all five subspaces.
        refs=(f,g);members=(f,g,h);prob=(1/3,1/3,1/3);alpha=(2/3,0,1/3)
        aim=min(dsub(f,v)+dsub(g,v) for v in range(5))
        charges=0.
        for density,px,ax in zip(members,prob,alpha):
            for ref,coef in zip(refs,(ax,2*px-ax)):
                charges+=coef*max(projected(ref,v)-projected(density,v) for v in range(5))
            charges+=px*entropy(density)
        charges-=(entropy(f)+entropy(g))/2
        dist=sum(px*py*(entropy(conv(x,y))-(entropy(x)+entropy(y))/2)
                 for x,px in zip(members,prob) for y,py in zip(members,prob))
        subgroup_cost=min(2*sum(u*dsub(z,v) for u,z in zip(prob,members)) for v in range(5))
        assert aim<=charges+subgroup_cost+TOL and subgroup_cost<=5*dist+TOL
    print(f"{trials} directly enumerated Dirichlet group experiments for the new channel, cover, cluster, substitution and reference inequalities.",flush=True)


def high_rank_small_bias(rng, trials):
    """Evaluate jointly observed posterior stars with their full, untruncated laws."""
    from math import comb

    def star_law(length, p):
        k = np.arange(length)
        # k counts the ones among the length-1 observed differences to the root.
        joint0 = (1-p)**(length-k) * p**k
        joint1 = p**(length-k) * (1-p)**k
        weight = joint0 + joint1
        mass = weight * np.array([comb(length-1, int(i)) for i in k], dtype=float)
        assert abs(mass.sum() - 1) < 1e-12
        return -mass @ np.log2(weight), mass, joint1/weight

    maxrank = 0
    for i in range(trials):
        n, m = map(int, rng.integers(10, 65, size=2))
        p, q = rng.uniform(.44, .56, size=2)
        blocks = {k: star_law(k, p) for k in (n-2, n-1, n)}
        others = {k: star_law(k, q) for k in (m-1, m)}
        def observed(a, b):
            ha, ma, xa = blocks[a]
            hb0, mb, xb = others[b]
            xor = xa[:, None] + xb - 2*xa[:, None]*xb
            binary_entropy = -(xlogy(xor, xor) + xlogy(1-xor, 1-xor)) / np.log(2)
            return ha + hb0 + ma @ binary_entropy @ mb
        assert 2*blocks[n-1][0] >= blocks[n-2][0]+blocks[n][0]-TOL
        assert observed(n-1,m)+observed(n,m-1) >= observed(n-1,m-1)+observed(n,m)-TOL
        maxrank = max(maxrank, n+m-1)
    if trials:
        print(f"{trials} full-law small-bias star overlaps through rank {maxrank}; every nonconstant input parity has bias at most 0.12.", flush=True)


def numerical_batch(job):
    from types import SimpleNamespace
    mode, ref, klmode, special, keys, small_names, small_matrix, use, small_plan, names, matrix, plan, counts, seed=job
    m=SimpleNamespace(mode=mode,ref=ref,kl=klmode,kl_inner=special)
    rng=np.random.default_rng(seed)
    worst=0.
    for sample_type,count,allkeys,ns,mat,plans in [
            (Samples,counts[0],[k for k,ok in zip(keys,use) if ok],small_names,small_matrix,small_plan),
            (Rare,counts[1],keys,names,matrix,plan)]:
        for i in range(0,count,96):
            samples=sample_type(rng,min(96,count-i))
            t,base,fixed=samples.inputs(m)
            vals=[fixed[k] for k in (-3,-2,-1)]
            vals.extend(np.zeros(samples.n) if k[0]=="proxy" else samples.atom(m,k,t,base) for k in allkeys)
            gaps=mat @ fill_proxy(np.asarray(vals),plans)
            gap=float(np.min(gaps))
            if not np.all(np.isfinite(gaps)) or gap < -TOL:
                raise ValueError((mode,sample_type.__name__,ns[np.unravel_index(gaps.argmin(),gaps.shape)[0]],gap))
            worst=min(worst,gap)
    return worst


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=3000)
    ap.add_argument("--ambient", type=int, default=2500)
    ap.add_argument("--rare", type=int, default=2048)
    ap.add_argument("--seed", type=int, default=13152026)
    ap.add_argument("--weights", default=str(ROOT / "r5_weights.json"))
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)
    data = json.loads(open(args.weights).read())
    exact_pair_checks()
    channel_distribution_checks(rng,min(192,args.ambient))
    high_rank_small_bias(np.random.default_rng([args.seed, 128]), min(512,args.ambient))
    independent_flip_trials(rng, min(args.ambient, 256))
    folded_orbit_trials(rng, min(args.ambient, 32))
    models = matrices(data)
    uniform_trials(data, rng, args.trials)
    quotient_trials(rng, args.ambient)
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
    jobs=[]
    for index,((m,small_names,small_mat,use,small_plan),(_,names,mat)) in enumerate(zip(small,models)):
        keys=list(m.symbols)
        plan=proxy_plan(m,names,mat,[-3,-2,-1]+keys)
        jobs.append((m.mode,m.ref,m.kl,getattr(m,"kl_inner",False),keys,small_names,small_mat,use,small_plan,
                     names,mat,plan,(args.trials,args.rare),[args.seed,index,5]))
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(max_workers=min(4,len(jobs))) as workers:
        worst=min(workers.map(numerical_batch,jobs))
    family_trials(rng, args.ambient)
    print(
        f"{args.trials} affine product and {args.rare} sparse nonlinear experiments per certified row; nonlinear minimum slack {worst:.3g}; "
        f"{args.ambient} ambient tests across dimensions 2 through 8, seed {args.seed}."
    )


if __name__ == "__main__":
    main()
