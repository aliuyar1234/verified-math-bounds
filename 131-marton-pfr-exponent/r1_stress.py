"""Numerical falsification of the exact PFR certificate on concrete finite laws."""

import argparse
from functools import lru_cache
import numpy as np
from scipy.sparse import csr_matrix
import r1_cert as cert

TOL = 3e-8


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


def dist(p, q):
    return entropy(conv(p, q)) - (entropy(p) + entropy(q)) / 2


def random_basis(rng, m):
    if m == 1:
        return [1]
    b = [1 << i for i in range(m)]
    for _ in range(4 * m):
        i, j = rng.choice(m, 2, replace=False)
        b[i] ^= b[j]
    return b


def vectors(b):
    xs = [0]
    for v in b:
        xs += [x ^ v for x in xs]
    return np.array(xs, dtype=int)


def law(rng, m, kind):
    n = 2**m
    xs = np.arange(n)
    b = random_basis(rng, m)
    k = rng.integers(0, m + 1)
    sub = vectors(b[:k])
    t = int(rng.integers(n))
    noise = 10 ** rng.uniform(-8, -0.5)
    if kind == 0:  # an exact or perturbed affine subspace
        p = np.zeros(n)
        p[t ^ sub] = 1 / len(sub)
        p = (1 - noise) * p + noise / n
    elif kind == 1:  # a Hamming ball in a random linear basis
        idx = vectors(b)
        radius = int(rng.integers(m + 1))
        p = np.zeros(n)
        p[t ^ idx] = np.array([j.bit_count() <= radius for j in range(n)], dtype=float)
    elif kind == 2:  # two unequal subspace components
        p = np.zeros(n)
        p[sub ^ t] = 1 / len(sub)
        sub2 = vectors(random_basis(rng, m)[: rng.integers(0, m + 1)])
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
        p[vectors(b) ^ t] = p0
    return p / p.sum(), b


@lru_cache(maxsize=None)
def maps(q, n, s):
    digits = np.indices((q,) * n, dtype=np.int16).reshape(n, -1)
    idx = np.zeros(digits.shape[1], dtype=np.int32)
    for v in cert.basis(s):
        idx = q * idx + np.bitwise_xor.reduce(digits[list(cert.bits(v))], axis=0)
    return idx


def row_entropy(weights, q, n, s):
    return entropy(np.bincount(maps(q, n, s), weights=weights))


def independent_weights(laws):
    out = np.array([1.0])
    for p in laws:
        out = np.multiply.outer(out, p).reshape(-1)
    return out


@lru_cache(maxsize=None)
def small_subgroups(q):
    seen = {1}
    todo = [1]
    for s in todo:
        for i in range(1, q):
            t = cert.extend(s, i)
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return [np.array(list(cert.bits(s))) for s in todo]


def coset_ids(sub, n):
    ids = np.arange(n)
    for v in sub:
        ids = np.minimum(ids, np.arange(n) ^ v)
    return ids


def subgroup_distance(p, ids, dim):
    return entropy(np.bincount(ids, weights=p)) + (dim - entropy(p)) / 2


def mref(p, q):
    return min(
        subgroup_distance(p, ids, np.log2(len(s)))
        + subgroup_distance(q, ids, np.log2(len(s)))
        for s in small_subgroups(len(p))
        for ids in [coset_ids(s, len(p))]
    )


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
    """Test the extra smoothed-reference bound on a three-copy linear state."""
    q = len(mask)
    ua = mask.astype(float) / mask.sum()
    wts = independent_weights([ua] * 3)
    v = int(rng.integers(1, 8))
    L = 1
    for z in rng.permutation(np.arange(1, 8)):
        trial = cert.extend(L, int(z))
        if not (trial >> v) & 1 and rng.random() < 0.35:
            L = trial
    W = cert.span([w for w in cert.basis(L) if rng.random() < 0.5])
    shift = int(rng.choice(list(cert.bits(L))))
    u = v ^ shift
    i = int(rng.choice(list(cert.bits(u))))
    K = sum(1 << l for l in cert.bits(L) if not ((l >> i) & 1))
    H = lambda s: row_entropy(wts, q, 3, s)
    hv = H(cert.extend(W, v)) - H(W)
    info = H(cert.extend(K, u)) - H(K) - H(cert.extend(L, u)) + H(L)
    wi = maps(q, 3, W)
    vi = maps(q, 3, cert.span([v]))
    pval = 0.0
    for j in np.unique(wi):
        use = wi == j
        z = np.bincount(vi[use], weights=wts[use], minlength=q)
        if z.sum():
            pval += z.sum() * kl_penalty4(z / z.sum(), mask)
    if 2 * pval > hv - np.log2(mask.sum()) + 2 * info + TOL:
        raise AssertionError("KL state bound")


class CheckRows:
    def __init__(self, names):
        selected = {}
        for tag, rows, norm in names:
            weights = cert.CERTIFICATES[tag][1]
            lookup = dict(rows)
            for name, _ in weights:
                row = lookup[name]
                selected[tuple(sorted(row.items()))] = row
        self.keys = sorted(set().union(*(row.keys() for row in selected.values())))
        self.matrix = csr_matrix(
            [[float(r.get(k, 0)) for k in self.keys] for r in selected.values()]
        )
        self.nrow = self.matrix.shape[0]

    def check(self, vals):
        gaps = self.matrix @ np.array([vals[k] for k in self.keys])
        if np.min(gaps) < -TOL:
            raise AssertionError(("concrete certificate row", float(np.min(gaps))))


def small_trials(rng, tests):
    groups = list(cert.datasets())
    rows_inner = CheckRows(
        [g for g in groups if g[0].startswith("bootstrap") and g[0] != "bootstrap0"]
    )
    rows_outer = CheckRows([g for g in groups if g[0] == "bootstrap0"])
    rows_same = CheckRows([g for g in groups if g[0].endswith("XXXXXX")])
    rows_diff = CheckRows([g for g in groups if g[0].endswith("XXXYYY")])
    queues = {1: [], 2: []}
    for i in range(tests):
        width = 1 if i % 5 == 0 else 2
        q = 2**width
        order = np.arange(q)
        p, _ = law(rng, width, i % 9)
        y, _ = law(rng, width, (i // 9 + i) % 9)
        reference, _ = law(rng, width, (i // 5 + 3) % 9)
        batch = []
        for group, laws, z in [
            (rows_same, [p] * 6, mref(p, p)),
            (rows_diff, [p] * 3 + [y] * 3, mref(p, y)),
        ]:
            w = independent_weights(laws)
            vals = {k: row_entropy(w, q, 6, k) for k in group.keys if k > 0}
            vals[-1] = z
            group.check(vals)
            batch.append(vals)
        wr = independent_weights([p] * 4)
        h = entropy(p)
        if i % 2:
            minimum = mref(reference, reference)
            tau = lambda x: dist(reference, x)
        else:
            mask = rng.random(q) < rng.uniform(0.1, 0.9)
            mask[int(rng.integers(q))] = True
            check_kl_state(rng, mask)
            tau = lambda x: kl_penalty4(x, mask)
            minimum = min(
                2 * tau(np.bincount(g, minlength=q) / len(g))
                for g in small_subgroups(q)
            )
        vals = {
            k: row_entropy(wr, q, 4, k) - cert.dimension(k) * h
            for k in rows_outer.keys
            if k > 0
        }
        vals[-1] = minimum - 2 * tau(p)
        rows_outer.check(vals)
        batch.append(vals)
        # Random C with sparse, skewed or structured posteriors A|C.
        pc = y
        mu = np.array([law(rng, width, (i + j) % 9)[0] for j in range(q)])
        ab = np.array([mu[j][order ^ j] for j in order])
        margA = pc @ mu
        margB = pc @ ab
        t = sum(pc[j] * entropy(mu[j]) for j in order)
        hc = entropy(pc)
        miAB = entropy(margA) + entropy(margB) - t - hc
        miSum = entropy(margA) + entropy(margB) - 2 * t
        z = minimum - 2 * sum(pc[j] * tau(mu[j]) for j in order)
        # Tuple axes are (C,Z_1,...,Z_4); the first axis is the slowest.
        wa = np.array([independent_weights([u] * 4) for u in mu])
        wb = np.array([independent_weights([u] * 4) for u in ab])
        a = (pc[:, None] * wa).ravel()
        b = (pc[:, None] * wb).ravel()
        vals = {-1: z, -2: miAB, -3: miSum}
        for k in rows_inner.keys:
            if k > 0:
                vals[k] = (
                    sum(pc[j] * row_entropy(wa[j], q, 4, k) for j in order)
                    - cert.dimension(k) * t
                )
            elif k < -3:
                s = -k - 10
                vals[k] = (
                    row_entropy(a, q, 5, s) + row_entropy(b, q, 5, s)
                ) / 2 - cert.dimension(s) * t
        rows_inner.check(vals)
        batch.append(vals)
        queues[width] = (queues[width] + [batch])[-6:]
        dimension = 2 + i % 7
        blocks = queues[2][-(dimension // 2) :] + (
            queues[1][-1:] if dimension % 2 else []
        )
        if len(queues[2]) >= dimension // 2 and (dimension % 2 == 0 or queues[1]):
            # Independent block products have additive entropy coordinates.
            # For boot rows use the sum of the block chain penalties (prefix conditioning);
            # its subgroup minimum adds by the subgroup-fibre identity in the proof.
            for j, g in enumerate((rows_same, rows_diff, rows_outer, rows_inner)):
                g.check({k: sum(block[j][k] for block in blocks) for k in g.keys})
    return rows_outer.nrow + rows_inner.nrow + rows_same.nrow + rows_diff.nrow


def add_slices(mask, n):
    vals = np.flatnonzero(mask)
    return np.unique(np.bitwise_xor.outer(vals, vals))


def ambient_trials(rng, total):
    pair = float(cert.F(*cert.CERTIFICATES["literature-XXXYYY"][0]))
    sym = float(cert.F(*cert.CERTIFICATES["literature-XXXXXX"][0])) / 2
    covering = 1810 / 221
    maxratio = 0.0
    for i in range(total):
        m = 2 + (i % 7)
        n = 2**m
        ids0 = np.arange(n)
        p, b = law(rng, m, (i // 7) % 9)
        y, by = law(rng, m, (i // 63 + i // 7) % 9)
        mask = None
        if i % 4 == 0:
            mask = p > 0
        elif i % 4 == 1:
            mask = p >= np.quantile(p, 0.67)
        elif i % 4 == 2:
            mask = p > 1 / n
        else:
            mask = rng.random(n) < rng.uniform(0.015, 0.99)
        if not mask.any():
            mask[int(np.argmax(p))] = 1
        pset = mask.astype(float) / mask.sum()
        adds = add_slices(mask, n)
        doubling = len(adds) / mask.sum()
        dxy = dist(p, y)
        dxx = dist(p, p)
        bestpair = np.inf
        bestsym = np.inf
        bestcover = np.inf
        # The attaining witness is sufficient in any dimension.
        # Include pair-specific subspaces, all coordinate prefixes and noise directions.
        candidates = [
            vectors(base[:j])
            for base in (b, by, [1 << j for j in range(m)])
            for j in range(m + 1)
        ]
        # Level sets can be affine subspaces different from either generator basis.
        # Annihilators from large Fourier coefficients recover those orientations.
        spectra = [np.abs(fwht(u)) for u in (p, y, pset)]
        spectra.append(spectra[0] + spectra[1])
        for spectrum in spectra:
            group = np.arange(n)
            for freq in np.argsort(-spectrum):
                if freq == 0:
                    continue
                new = group[
                    np.array([(int(x) & int(freq)).bit_count() % 2 == 0 for x in group])
                ]
                if len(new) < len(group):
                    candidates.append(new)
                    group = new
                if len(group) == 1:
                    break
        if m <= 3:
            candidates += small_subgroups(n)
        for v in candidates:
            ids = coset_ids(v, n)
            dim = np.log2(len(v))
            dv = subgroup_distance(p, ids, dim)
            bestsym = min(bestsym, dv)
            bestpair = min(bestpair, dv + subgroup_distance(y, ids, dim))
            if len(v) <= mask.sum():
                bestcover = min(bestcover, len(np.unique(ids[mask])))
        if (
            bestpair > pair * dxy + TOL
            or bestsym > sym * dxx + TOL
            or bestcover > 2 * doubling**covering + TOL
        ):
            raise AssertionError(
                (
                    "witness search",
                    i,
                    m,
                    bestpair,
                    dxy,
                    bestsym,
                    dxx,
                    bestcover,
                    doubling,
                )
            )
        if dxy > 1e-6:
            maxratio = max(maxratio, bestpair / dxy)
        # Exact subgroup KL formula, an arbitrary channel and the optimizer.
        v = candidates[int(rng.integers(len(candidates)))]
        uv = np.zeros(n)
        uv[v] = 1 / len(v)
        ci = coset_ids(v, n)
        counts = np.bincount(ci, weights=mask, minlength=n)
        mstar = counts.max()
        shift = int(np.argmax(counts))
        target = np.log2(mask.sum() / mstar)
        opt = uv[ids0 ^ shift]
        comp = conv(pset, opt)
        achieved = kl(uv, comp)
        if abs(achieved - target) > TOL or kl(uv, conv(pset, y)) < target - TOL:
            raise AssertionError(("KL subgroup formula", i))
        cover_v = len(np.unique(ci[mask]))
        if cover_v * mstar > len(adds):
            raise AssertionError(("disjoint translated slices", i))
        # KL data processing and the conditional cross-entropy identity.
        q0 = (y + 1 / n) / 2
        if kl(conv(p, pset), conv(q0, pset)) > kl(p, q0) + TOL:
            raise AssertionError("KL convolution")
        half = (ids0 & (n // 2)) > 0
        postcost = 0.0
        posth = 0.0
        for region in (half, ~half):
            weight = p[region].sum()
            if weight > 0:
                cond = np.where(region, p / weight, 0)
                postcost += weight * kl(cond, q0)
                posth += weight * entropy(cond)
        if abs(postcost - kl(p, q0) - entropy(p) + posth) > TOL:
            raise AssertionError("conditional KL")
    return maxratio


def exhaustive_three_bits():
    """All nonempty subsets, all subgroups, and all ordered input pairs."""
    q = 8
    points = np.arange(q)
    masks = ((np.arange(1, 1 << q)[:, None] >> points) & 1).astype(float)
    sizes = masks.sum(axis=1)
    laws = masks / sizes[:, None]
    ent = np.log2(sizes)
    # Counts of sums, using the unnormalized XOR character table.
    table = np.array(
        [[(-1) ** ((i & j).bit_count()) for j in range(q)] for i in range(q)]
    )
    spectra = masks @ table
    counts = (spectra[:, None, :] * spectra[None, :, :]) @ table // q
    assert np.all(counts >= 0)
    probs = counts / (sizes[:, None, None] * sizes[None, :, None])
    logs = np.zeros_like(probs)
    np.log2(probs, out=logs, where=probs > 0)
    dxy = -(probs * logs).sum(axis=-1) - (ent[:, None] + ent[None, :]) / 2
    costs = []
    covers = []
    for group in small_subgroups(q):
        ids = coset_ids(group, q)
        costs.append([subgroup_distance(p, ids, np.log2(len(group))) for p in laws])
        covers.append(
            [
                len(np.unique(ids[mask > 0])) if len(group) <= sz else np.inf
                for mask, sz in zip(masks, sizes)
            ]
        )
    dd = np.array(costs)
    best = np.min(dd[:, :, None] + dd[:, None, :], axis=0)
    pair = float(cert.F(*cert.CERTIFICATES["literature-XXXYYY"][0]))
    sym = float(cert.F(*cert.CERTIFICATES["literature-XXXXXX"][0])) / 2
    assert np.all(best <= pair * dxy + TOL)
    assert np.all(np.diag(best) / 2 <= sym * np.diag(dxy) + TOL)
    doubling = (counts[np.arange(len(sizes)), np.arange(len(sizes))] > 0).sum(
        axis=1
    ) / sizes
    assert np.all(np.min(covers, axis=0) <= 2 * doubling ** (1810 / 221) + TOL)
    return len(sizes) ** 2


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--small", type=int, default=2000)
    parser.add_argument("--ambient", type=int, default=3500)
    parser.add_argument("--seed", type=int, default=1311804)
    args = parser.parse_args()
    rng = np.random.default_rng(args.seed)
    pairs = exhaustive_three_bits()
    nrows = small_trials(rng, args.small)
    ratio = ambient_trials(rng, args.ambient)
    print(
        f"{pairs} ordered pairs of nonempty subsets of the three-bit cube, with all subspaces enumerated."
    )
    cert.liao_primary_ray()
    print(
        f"{args.small} concrete one- and two-bit copy diagrams plus block products through eight dimensions, {nrows} selected row vectors per trial."
    )
    print(
        f"{args.ambient} ambient trials in dimensions 2 through 8. Largest witnessed two-law ratio {ratio:.7f}."
    )
    print(
        f"PASS, seed {args.seed}. Primal ray feasibility is checked by exact arithmetic in r1_cert.py."
    )
