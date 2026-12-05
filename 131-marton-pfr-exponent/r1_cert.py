"""Exact PFR certificate replay; optional numerical discovery with --search.

A coefficient vector is an integer bit mask. A coefficient subspace is an
integer whose set bits are its vectors, including zero. Sparse dictionaries
represent linear combinations of joint entropies. The default run checks
embedded primal points and Farkas identities without invoking a solver.
"""

from collections import Counter
from fractions import Fraction

F = Fraction
from functools import lru_cache
from itertools import combinations, product
import argparse


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


@lru_cache(maxsize=400000)
def extend(space, v):
    if (space >> v) & 1:
        return space
    return space | sum(1 << (u ^ v) for u in bits(space))


def span(vectors):
    s = 1
    for v in vectors:
        s = extend(s, v)
    return s


def basis(s):
    chosen, t = [], 1
    for x in bits(s):
        if not (t >> x) & 1:
            chosen.append(x)
            t = extend(t, x)
    return chosen


def lin(*terms):
    out = Counter()
    for weight, row in terms:
        for i, k in row.items():
            out[i] += weight * k
    return {i: k for i, k in out.items() if k}


class Model:
    """Ordinary entropy of linear images, modulo iid copy symmetries."""

    def __init__(self, kinds, full=True):
        self.kinds, self.n = kinds, len(kinds)
        self.orbits = {1: 1}
        self.rows = []
        self.perm = []
        for j in range(self.n - 1):
            if kinds[j] == kinds[j + 1]:

                def swap(x, j=j):
                    return x ^ ((3 << j) if ((x >> j) ^ (x >> (j + 1))) & 1 else 0)

                self.perm.append([swap(x) for x in range(1 << self.n)])
        if full:
            self.build_shannon()

    def canon(self, s):
        if s not in self.orbits:
            seen, todo = {s}, [s]
            for t in todo:
                for p in self.perm:
                    new = sum(1 << p[u] for u in bits(t))
                    if new not in seen:
                        seen.add(new)
                        todo.append(new)
            r = min(seen)
            for t in seen:
                self.orbits[t] = r
        return self.orbits[s]

    @lru_cache(maxsize=None)
    def H(self, s):
        # The minimal coordinate components of the row space are disjoint.
        blocks = []
        for v in basis(s):
            touching = [b for b in blocks if b & v]
            blocks = [b for b in blocks if not b & v]
            blocks.append(v | sum(touching))
        ans = Counter()
        for b in blocks:
            ans[self.canon(span([u & b for u in basis(s)]))] += 1
        return dict(ans)

    def build_shannon(self):
        seen, todo, unique = {1}, [1], set()
        for s in todo:
            cosets = []
            unused = ((1 << (1 << self.n)) - 1) ^ s
            while unused:
                v = (unused & -unused).bit_length() - 1
                t = extend(s, v)
                unused ^= t ^ s
                r = self.canon(t)
                if r not in seen:
                    seen.add(r)
                    todo.append(r)
                cosets.append((v, t))
            rows = []
            if len(cosets) == 1:
                v, t = cosets[0]
                rows.append((("inc", s, v), lin((1, self.H(t)), (-1, self.H(s)))))
            for (v, t), (w, u) in combinations(cosets, 2):
                rows.append(
                    (
                        ("cmi", s, v, w),
                        lin(
                            (1, self.H(t)),
                            (1, self.H(u)),
                            (-1, self.H(s)),
                            (-1, self.H(extend(t, w))),
                        ),
                    )
                )
            for name, row in rows:
                key = tuple(sorted(row.items()))
                if row and key not in unique:
                    self.rows.append((name, row))
                    unique.add(key)
        self.space_count = len(todo)

    def cond(self, w, v):
        return lin((1, self.H(extend(w, v))), (-1, self.H(w)))

    def d(self, f, g):
        W, u = f
        V, v = g
        join = span(basis(W) + basis(V))
        return lin(
            (1, self.cond(join, u ^ v)),
            (-F(1, 2), self.cond(W, u)),
            (-F(1, 2), self.cond(V, v)),
        )


def states(t):
    # A conditional law of one linear form, indexed by a complementary tuple.
    todo = [1]
    seen = {1}
    for s in todo:
        masks = list(bits(s))
        for v in range(1, 1 << t):
            if v in masks:
                continue
            u = extend(s, v)
            if u not in seen:
                seen.add(u)
                todo.append(u)
            if v == min(v ^ w for w in masks):
                supp = v
                for w in masks:
                    supp |= w
                if supp == (1 << t) - 1:
                    yield s, v


def place(f, inds):
    def lift(x):
        return sum(1 << inds[i] for i in bits(x))

    return span(lift(z) for z in basis(f[0])), lift(f[1])


def pairs(kinds, source):
    indices = {k: [i for i, t in enumerate(kinds) if t == k] for k in set(kinds)}
    chosen = []
    for pat, state in source:
        idx = []
        for k in pat:
            if not indices[k]:
                return None
            idx.append(indices[k].pop(0))
        chosen.append(place(state, idx))
    return chosen


DIAG = F(857363397, 200000000)
GENERAL = F(4792457, 1000000)


def explore(
    kinds, cap, diagonal=DIAG, general=GENERAL, cyclic=None, solve=True, verbose=True
):
    model = Model(kinds)
    labels = sorted(set(kinds))
    ref = [(k, (1, 1)) for k in labels]
    # The absorbed coefficient is twice the common reference penalty.
    pats = []
    for t in range(1, cap + 1):
        for nx in range(t + 1):
            pat = "X" * nx + "Y" * (t - nx)
            if any(pat.count(k) > kinds.count(k) for k in "XY"):
                continue
            for f in states(t):
                pats.append((pat, f))

    def dist(f, g):
        t = pairs(kinds, [f, g])
        return model.d(*t) if t else None

    costs = {}
    for f in pats:
        vals = [dist(r, f) for r in ref]
        if all(z is not None for z in vals):
            costs[f] = lin(*[(F(1, len(ref)), z) for z in vals])
    primary = dist(ref[0], ref[-1])
    bounds = []
    cached = set()
    for ix, f in enumerate(pats):
        if f not in costs:
            continue
        for g in pats[ix:]:
            if g not in costs:
                continue
            d = dist(f, g)
            if d is None:
                continue
            same = f == g
            coeff = diagonal if same else general
            row = lin((1, costs[f]), (1, costs[g]), (coeff, d), (-1, {-1: 1}))
            key = tuple(sorted(row.items()))
            if key not in cached:
                cached.add(key)
                bounds.append((("move", f, g, coeff), row))
    if cyclic is not None:
        profiles = cyclic if isinstance(cyclic[0], tuple) else (cyclic,)
        for aa, bb in profiles:
            for f, cost in costs.items():
                pat, state = f
                inds = pairs(kinds, [f])[0]
                w, v = inds
                bas = basis(w)
                if not bas:
                    continue
                top = extend(w, v)
                for mask in range(1, 1 << len(bas)):
                    pivot = next(bits(mask))
                    b = bas[pivot]
                    k = span(
                        [
                            z ^ (b if (mask >> i) & 1 else 0)
                            for i, z in enumerate(bas)
                            if i != pivot
                        ]
                    )
                    j = extend(k, v)
                    l = extend(k, v ^ b)
                    x = lin(
                        (1, model.H(j)),
                        (1, model.H(l)),
                        (-1, model.H(k)),
                        (-1, model.H(top)),
                    )
                    info = lin(
                        (2, model.H(w)),
                        (1, model.H(j)),
                        (1, model.H(l)),
                        (-2, model.H(k)),
                        (-2, model.H(top)),
                    )
                    row = lin((2, cost), (aa, x), (bb, info), (-1, {-1: 1}))
                    key = tuple(sorted(row.items()))
                    if key not in cached:
                        cached.add(key)
                        bounds.append((("cyclic", f, mask, aa, bb), row))
    rows = model.rows + bounds
    vs = sorted(set().union(*(row.keys() for _, row in rows)))
    if not solve:
        return model, rows, vs, primary
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    import numpy as np

    idx = {v: i for i, v in enumerate(vs)}

    def vec(row):
        return [float(row.get(v, 0)) for v in vs]

    ii = []
    jj = []
    vv = []
    for i, (_, row) in enumerate(rows):
        for k, v in row.items():
            ii.append(i)
            jj.append(idx[k])
            vv.append(-float(v))
    A = coo_matrix((vv, (ii, jj)), shape=(len(rows), len(vs))).tocsr()
    r = linprog(
        vec({-1: -1}),
        A_ub=A,
        b_ub=np.zeros(len(rows)),
        A_eq=[vec(primary)],
        b_eq=[1],
        bounds=(None, None),
        method="highs",
    )
    if not r.success:
        raise ValueError(r.message)
    if not verbose:
        return model, rows, vs, primary, r
    print(
        kinds,
        "orbit count",
        model.space_count,
        "columns",
        len(vs),
        "Shannon rows",
        len(model.rows),
        "distinct moves",
        len(bounds),
        "upper",
        -r.fun,
        flush=True,
    )
    selected = [
        (rows[i][0], float(-z)) for i, z in enumerate(r.ineqlin.marginals) if z < -1e-8
    ]
    print("dual support", len(selected), flush=True)
    for name, w in selected:
        print(name, round(w, 9))
    return model, rows, vs, primary, r


ONE = F(1)
XVAR = -2
SVAR = -3
OBJ = -1
xx = {XVAR: 1}
ss = {SVAR: 1}
goal = {OBJ: 1}


def add(*t):
    return lin(*[(1, a) for a in t])


def sub(a, b):
    return lin((1, a), (-1, b))


def scale(a, k):
    return lin((k, a))


def block_key(a):
    return tuple(sorted(a.items()))


def dimension(s):
    return s.bit_count().bit_length() - 1


def support(s):
    v = 0
    for z in basis(s):
        v |= z
    return v


@lru_cache(maxsize=None)
def topsub(s):
    b = basis(s)
    for_result = []
    for mask in range(1, 1 << len(b)):
        i = next(bits(mask))
        k = span(
            [v ^ (b[i] if (1 << j) & mask else 0) for j, v in enumerate(b) if i != j]
        )
        for_result.append((k, b[i]))
    return for_result


def key_uniq(seq):
    return list(dict((block_key(e), e) for e in seq).values())


class Boot(Model):
    """Rank-normalized conditional or unconditional diagram for inverse bootstrapping."""

    def __init__(self, n, inner):
        self.inner = inner
        Model.__init__(self, "X" * n, full=False)
        self.build_shannon()
        self.rows = [(name, row) for name, row in self.rows if name[0] == "cmi"]
        # Single-coordinate entropy has already been subtracted.
        if inner:
            self.ext = Model("Z" + "X" * n, full=False)
            reflect = [
                i ^ (1 if (i >> 1).bit_count() % 2 else 0) for i in range(1 << (n + 1))
            ]
            self.ext.perm.append(reflect)
            self.ext.H = self.U
            self.ext.build_shannon()
            self.rows.extend(
                (("unc",) + name, row)
                for name, row in self.ext.rows
                if name[0] == "cmi"
            )
            for s in set(self.ext.orbits.values()):
                if s & 2:
                    continue
                proj = span(x >> 1 for x in basis(s))
                self.rows.append((("dropC", s), sub(self.U(s), self.H(proj))))
            self.rows.extend([(("x",), xx), (("s",), ss)])
        for s in set(self.orbits.values()):
            self.rows.append((("piv", s), self.H(s)))
        self.primary = self.H(span([3]))
        self.invrows = []
        self.branches = []

    @lru_cache(maxsize=None)
    def H(self, s):
        raw = super().H(s).copy()
        raw.pop(3, None)
        return raw

    @lru_cache(maxsize=None)
    def U(self, s):
        if s == 1:
            return {}
        p = span([v >> 1 for v in basis(s)])
        if s & 2:
            return add(sub(ss, xx), self.H(p))
        k = self.ext.canon(s)
        if k == 5:
            return scale(ss, F(1, 2))
        return {-(k + 10): 1}

    def addstates(self, cap):
        fs = []
        for t in range(1, cap + 1):
            duplicates = {}
            for w, v in states(t):
                u = extend(w, v)
                # Independent of the chosen representative.
                key = (self.canon(w), self.canon(u), self.canon(span([v])))
                # Different flags can have identical three labels. Discarding some
                # merely restricts this candidate menu.
                if key not in duplicates:
                    duplicates[key] = (w, v)
            for w, v in duplicates.values():
                fs.append((t, w, v))

        def cost(f):
            t, w, v = f
            hf = self.cond(w, v)
            cand = [sub(scale(self.H(span([v ^ a])), 2), hf) for a in bits(w)]
            blocks = []
            for b in basis(w):
                touching = [z for z in blocks if z & b]
                blocks = [z for z in blocks if not z & b] + [b | sum(touching)]
            used = sum(blocks)
            for i in bits(((1 << t) - 1) ^ used):
                blocks.append(1 << i)
            for block in blocks:
                if block == (1 << t) - 1:
                    continue
                g = v & block
                wg = span([a & block for a in basis(w)])
                if (wg >> g) & 1:
                    continue
                hg = self.cond(wg, g)
                for a in bits(wg):
                    cand.append(add(scale(self.H(span([g ^ a])), 2), hf, scale(hg, -2)))
            return key_uniq(cand)

        for t, w, v in fs:
            costs = cost((t, w, v))
            if 2 * t <= self.n:
                g = place((w, v), list(range(t, 2 * t)))
                d = self.d((w, v), g)
                self.invrows.extend((d, k) for k in costs)
            if w == 1:
                continue

            def insert(F, w, v, k, j, l, top):
                x = lin((1, F(j)), (1, F(l)), (-1, F(top)), (-1, F(k)))
                s = lin((2, F(w)), (1, F(j)), (1, F(l)), (-2, F(top)), (-2, F(k)))
                for b in costs:
                    self.branches.append((x, s, b))

            for k, b in topsub(w):
                insert(self.H, w, v, k, extend(k, v), extend(k, v ^ b), extend(w, v))
            if self.inner:
                W = span([1] + [a << 1 for a in basis(w)])
                v2 = v << 1
                for k, b in topsub(W):
                    if k & 2:
                        continue
                    insert(
                        self.U,
                        W,
                        v2,
                        k,
                        extend(k, v2),
                        extend(k, v2 ^ b),
                        extend(W, v2),
                    )
        if self.inner:
            # Include C-retaining quotients for the unconditioned single-copy state as well.
            for t, w, v in fs:
                if w != 1:
                    continue
                W = 3
                k = 1
                v2 = v << 1
                top = extend(W, v2)
                j = extend(k, v2)
                l = extend(k, v2 ^ 1)
                x = lin(
                    (1, self.U(j)), (1, self.U(l)), (-1, self.U(top)), (-1, self.U(k))
                )
                si = lin(
                    (2, self.U(W)),
                    (1, self.U(j)),
                    (1, self.U(l)),
                    (-2, self.U(top)),
                    (-2, self.U(k)),
                )
                for b in cost((t, w, v)):
                    self.branches.append((x, si, b))
        # Two posterior families and their independent cross-pair form a mixture.
        for i, (t, w, v) in enumerate(fs):
            if t * 2 > self.n:
                continue
            f = (w, v)
            dff = self.d(f, place(f, list(range(t, 2 * t))))
            fcost = cost(fs[i])
            for j, (u, z, b) in enumerate(fs[:i]):
                if 2 * u > self.n:
                    continue
                g = (z, b)
                dgg = self.d(g, place(g, list(range(u, 2 * u))))
                dfg = self.d(f, place(g, list(range(t, t + u))))
                gcost = cost(fs[j])
                for prob in (F(1, 4), F(1, 2), F(3, 4)):
                    q = 1 - prob
                    dist = lin((prob * prob, dff), (2 * prob * q, dfg), (q * q, dgg))
                    for cf, cg in product(fcost, gcost):
                        self.invrows.append((dist, lin((prob, cf), (q, cg))))
        self.invrows = list(
            {(block_key(d), block_key(k)): (d, k) for d, k in self.invrows}.values()
        )
        self.branches = list(
            {
                (block_key(d), block_key(s), block_key(k)): (d, s, k)
                for d, s, k in self.branches
            }.values()
        )

    def make_rows(self, c, ab):
        rows = list(self.rows)
        for i, (d, k) in enumerate(self.invrows):
            rows.append((("inv", i), lin((c, d), (1, k), (-1, goal))))
        for j, (a, b) in enumerate(ab):
            for i, (x, s, k) in enumerate(self.branches):
                rows.append((("br", j, i), lin((a, x), (b, s), (1, k), (-1, goal))))
        return rows


PROFILE = tuple(
    tuple(F(str(v)) for v in pair)
    for pair in (("8.2", "5.6"), (7, 6), ("4.9", "7.3"), ("4.1", "8.4"), ("3.3", 11))
)
SELF_C = F(36, 5)
# Exact inverse coefficients stated in Song and Yue v2.
PUBLISHED_C = DIAG
PUBLISHED_A = GENERAL
PUBLISHED_BRANCH = (F(4), F(18, 5))


def relevant_boot():
    for inner, pairs_ in [(False, [None]), (True, PROFILE)]:
        model = Boot(4, inner)
        model.addstates(3 if inner else 4)
        rows = model.make_rows(SELF_C, PROFILE)
        for pair in pairs_:
            normalization = (
                lin((pair[0], xx), (pair[1], ss)) if inner else model.primary
            )
            yield model, rows, normalization


def row_dot(row, coordinates):
    return sum(F(v) * coordinates[k] for k, v in row.items())


def solve_exact(equations, n):
    """Row reduction with free coordinates set to zero."""
    basis_rows = {}
    for row, rhs in equations:
        r = {j: F(v) for j, v in row.items() if v}
        rhs = F(rhs)
        while r:
            pivot = min(r)
            v = r[pivot]
            if pivot not in basis_rows:
                basis_rows[pivot] = ({i: z / v for i, z in r.items()}, rhs / v)
                break
            b, c = basis_rows[pivot]
            rhs -= v * c
            for i, z in b.items():
                new = r.get(i, 0) - v * z
                if new:
                    r[i] = new
                else:
                    r.pop(i, None)
        else:
            if rhs:
                raise ValueError("inconsistent exact equations")
    out = [F(0)] * n
    for p, (row, b) in sorted(basis_rows.items(), reverse=True):
        out[p] = b - sum(z * out[j] for j, z in row.items() if j != p)
    return out, len(basis_rows)


def recover_dual(rows, normalization, support):
    # sum w_i row_i = gamma * normalization - objective
    rr = [rows[i][1] for i in support]
    lhs = rr + [scale(normalization, -1)]
    keys = set().union(*(r.keys() for r in lhs), goal)
    eqs = [
        ({i: r[k] for i, r in enumerate(lhs) if k in r}, -goal.get(k, 0))
        for k in sorted(keys)
    ]
    vals, _ = solve_exact(eqs, len(lhs))
    assert all(v >= 0 for v in vals[:-1])
    return vals[-1], [(rows[i][0], w) for i, w in zip(support, vals[:-1]) if w]


def recover_primal(rows, vs, normalization, approx):
    vmap = {k: i for i, k in enumerate(vs)}

    def vector(r):
        return {vmap[k]: v for k, v in r.items()}

    active = [
        r for _, r in rows if abs(sum(v * approx[vmap[k]] for k, v in r.items())) < 1e-8
    ]
    eqs = [(vector(normalization), 1)] + [(vector(r), 0) for r in active]
    vals, rank = solve_exact(eqs, len(vs))
    out = dict(zip(vs, vals))
    assert all(row_dot(r, out) >= 0 for _, r in rows)
    return out, rank


def numeric(rows, normalization):
    from scipy.sparse import coo_matrix
    import numpy as np
    from scipy.optimize import linprog

    vs = sorted(set().union(*(r.keys() for _, r in rows), normalization))
    idx = {v: i for i, v in enumerate(vs)}
    ii, jj, vv = [], [], []
    for i, (_, r) in enumerate(rows):
        for k, v in r.items():
            ii.append(i)
            jj.append(idx[k])
            vv.append(-float(v))
    A = coo_matrix((vv, (ii, jj)), shape=(len(rows), len(vs))).tocsr()
    obj = np.zeros(len(vs))
    obj[idx[OBJ]] = -1
    r = linprog(
        obj,
        A_ub=A,
        b_ub=np.zeros(len(rows)),
        A_eq=[[float(normalization.get(k, 0)) for k in vs]],
        b_eq=[1],
        bounds=(None, None),
        method="highs",
    )
    assert r.success, r.message
    return vs, r


def datasets():
    for i, (model, rows, norm) in enumerate(relevant_boot()):
        yield "bootstrap" + str(i), rows, norm
    for kinds in ["XXXXXX", "XXXYYY"]:
        for ext in (False, True):
            # The general coefficient c+1 follows by the mixed primary split.
            c, a, branch = (
                (PUBLISHED_C, PUBLISHED_A, PUBLISHED_BRANCH)
                if ext
                else (SELF_C, SELF_C + 1, PROFILE)
            )
            model, rows, vs, norm = explore(kinds, 4, c, a, cyclic=branch, solve=False)
            yield ("literature-" if ext else "standalone-") + kinds, rows, norm


# fmt: off
CERTIFICATES = {'bootstrap0': ((1589, 221),
                [(('inv', 1), (95, 221)), (('inv', 3), (90, 221)), (('br', 1, 82), (36, 221))],
                [(1589, 221), (1, 1), (316, 221), (316, 221), (2, 1), (411, 221), (411, 221)],
                7),
 'bootstrap1': ((40428, 41209),
                [(('unc', 'cmi', 1, 2, 4), (1394766, 206045)),
                 (('unc', 'cmi', 1, 2, 5), (1394766, 206045)),
                 (('unc', 'cmi', 65, 2, 3), (697383, 206045)),
                 (('unc', 'cmi', 129, 2, 3), (697383, 206045)),
                 (('inv', 0), (4267, 5887)),
                 (('br', 2, 56), (7578, 41209)),
                 (('br', 3, 56), (3762, 41209))],
                [(504254075, 2171879136),
                 (629540725, 2171879136),
                 (34505, 121104),
                 (380794955, 1085939568),
                 (949145, 2967048),
                 (82583765, 287803656),
                 (376205, 1483524),
                 (126812275, 542969784),
                 (117999635, 542969784),
                 (644797985, 2171879136),
                 (416525, 1483524),
                 (13706785, 38783556),
                 (87134855, 271484892),
                 (13710, 41209),
                 (455585, 1483524),
                 (82583765, 287803656),
                 (376205, 1483524),
                 (233625715, 723959712),
                 (215128715, 723959712),
                 (13546065, 40219984),
                 (263855, 847728),
                 (440546285, 2171879136),
                 (194025155, 1085939568),
                 (9740, 41209),
                 (9740, 41209),
                 (8919275, 41114808),
                 (317087165, 1085939568),
                 (132295595, 542969784),
                 (5770, 41209),
                 (6855, 41209),
                 (5770, 41209),
                 (6855, 41209),
                 (5770, 41209),
                 (155, 5887),
                 (40428, 41209),
                 (5615, 41209),
                 (578345, 2967048),
                 (578345, 2967048),
                 (11230, 41209),
                 (376205, 1483524),
                 (376205, 1483524)],
                41),
 'bootstrap2': ((53555040, 54422491),
                [(('cmi', 32769, 1, 2), (5556600, 54422491)),
                 (('unc', 'cmi', 1, 2, 4), (1332755424, 272112455)),
                 (('unc', 'cmi', 1, 2, 5), (1432214784, 272112455)),
                 (('unc', 'cmi', 1, 2, 12), (716107392, 272112455)),
                 (('unc', 'cmi', 1, 2, 13), (716107392, 272112455)),
                 (('unc', 'cmi', 65, 2, 3), (543829572, 272112455)),
                 (('unc', 'cmi', 129, 2, 3), (716107392, 272112455)),
                 (('inv', 0), (22880191, 54422491)),
                 (('inv', 4), (12348000, 54422491)),
                 (('br', 0, 5), (1776060, 54422491)),
                 (('br', 0, 28), (10378368, 54422491)),
                 (('br', 4, 57), (7039872, 54422491))],
                [(36834803, 217689964),
                 (76298599, 326534946),
                 (76298599, 326534946),
                 (99250043, 326534946),
                 (96222349, 326534946),
                 (41184253, 163267473),
                 (41529950, 163267473),
                 (36834803, 217689964),
                 (36834803, 217689964),
                 (76298599, 326534946),
                 (76298599, 326534946),
                 (99250043, 326534946),
                 (99250043, 326534946),
                 (96222349, 326534946),
                 (96222349, 326534946),
                 (41184253, 163267473),
                 (41529950, 163267473),
                 (44821184, 163267473),
                 (44821184, 163267473),
                 (48356816, 163267473),
                 (96222349, 326534946),
                 (91289059, 653069892),
                 (91289059, 653069892),
                 (11115154, 54422491),
                 (11115154, 54422491),
                 (11129908, 54422491),
                 (26678231, 108844982),
                 (26678231, 108844982),
                 (15589058, 163267473),
                 (25550933, 163267473),
                 (15589058, 163267473),
                 (25550933, 163267473),
                 (15589058, 163267473),
                 (3320625, 54422491),
                 (53555040, 54422491),
                 (7438200, 54422491),
                 (31922275, 163267473),
                 (31922275, 163267473),
                 (14876400, 54422491),
                 (41529950, 163267473),
                 (41529950, 163267473)],
                41),
 'bootstrap3': ((16964925120, 17117794433),
                [(('cmi', 32769, 1, 2), (1493954604, 17117794433)),
                 (('unc', 'cmi', 1, 2, 4), (78771813120, 17117794433)),
                 (('unc', 'cmi', 1, 2, 5), (78771813120, 17117794433)),
                 (('unc', 'cmi', 1, 2, 12), (49428460224, 17117794433)),
                 (('unc', 'cmi', 1, 2, 13), (49428460224, 17117794433)),
                 (('inv', 0), (1346279825, 17117794433)),
                 (('inv', 4), (3319899120, 17117794433)),
                 (('br', 0, 5), (2854051200, 17117794433)),
                 (('br', 0, 6), (2854051200, 17117794433)),
                 (('br', 1, 28), (3802189248, 17117794433)),
                 (('br', 4, 56), (415393920, 17117794433)),
                 (('br', 4, 57), (2525929920, 17117794433))],
                [(59294891408, 427944860825),
                 (3775073625, 17117794433),
                 (7450862325, 34235588866),
                 (124798017316, 427944860825),
                 (5038220180, 17117794433),
                 (8160297325, 34235588866),
                 (4385223700, 17117794433),
                 (59294891408, 427944860825),
                 (59294891408, 427944860825),
                 (3775073625, 17117794433),
                 (3775073625, 17117794433),
                 (124798017316, 427944860825),
                 (124798017316, 427944860825),
                 (5038220180, 17117794433),
                 (5038220180, 17117794433),
                 (8160297325, 34235588866),
                 (4385223700, 17117794433),
                 (112116866691, 427944860825),
                 (231455408507, 855889721650),
                 (5442237030, 17117794433),
                 (10785189135, 34235588866),
                 (46613740783, 427944860825),
                 (46613740783, 427944860825),
                 (6436370275, 34235588866),
                 (6436370275, 34235588866),
                 (3428469135, 17117794433),
                 (99435716066, 427944860825),
                 (99435716066, 427944860825),
                 (1303359055, 17117794433),
                 (2566505610, 17117794433),
                 (1303359055, 17117794433),
                 (2566505610, 17117794433),
                 (1303359055, 17117794433),
                 (1551688435, 17117794433),
                 (16964925120, 17117794433),
                 (2356239600, 17117794433),
                 (3370731650, 17117794433),
                 (3370731650, 17117794433),
                 (4712479200, 17117794433),
                 (4385223700, 17117794433),
                 (4385223700, 17117794433)],
                41),
 'bootstrap4': ((1725128064, 1726757629),
                [(('unc', 'cmi', 1, 1, 31), (1043257644, 8633788145)),
                 (('unc', 'cmi', 1, 2, 4), (39812898708, 8633788145)),
                 (('unc', 'cmi', 1, 2, 5), (40856156352, 8633788145)),
                 (('unc', 'cmi', 1, 2, 12), (26108191296, 8633788145)),
                 (('unc', 'cmi', 1, 2, 13), (26108191296, 8633788145)),
                 (('unc', 'cmi', 1, 2, 28), (39643790472, 8633788145)),
                 (('unc', 'cmi', 1, 2, 29), (2086515288, 8633788145)),
                 (('unc', 'cmi', 5, 1, 28), (39643790472, 8633788145)),
                 (('unc', 'cmi', 2147483649, 2, 4), (1043257644, 8633788145)),
                 (('unc', 'cmi', 85, 1, 25), (1043257644, 8633788145)),
                 (('inv', 0), (206469133, 1726757629)),
                 (('inv', 4), (463670064, 1726757629)),
                 (('br', 0, 5), (296059104, 1726757629)),
                 (('br', 0, 6), (296059104, 1726757629)),
                 (('br', 2, 28), (428003136, 1726757629)),
                 (('br', 4, 56), (36497088, 1726757629))],
                [(8122574390, 67343547531),
                 (351963410, 1726757629),
                 (351963410, 1726757629),
                 (19310253940, 67343547531),
                 (494429100, 1726757629),
                 (1196831575, 5180272887),
                 (1337772920, 5180272887),
                 (8122574390, 67343547531),
                 (8122574390, 67343547531),
                 (351963410, 1726757629),
                 (351963410, 1726757629),
                 (19310253940, 67343547531),
                 (19310253940, 67343547531),
                 (494429100, 1726757629),
                 (494429100, 1726757629),
                 (1196831575, 5180272887),
                 (1337772920, 5180272887),
                 (5826005485, 22447849177),
                 (5826005485, 22447849177),
                 (494429100, 1726757629),
                 (542918140, 1726757629),
                 (6525357275, 67343547531),
                 (6525357275, 67343547531),
                 (311009125, 1726757629),
                 (311009125, 1726757629),
                 (1028288140, 5180272887),
                 (5095650600, 22447849177),
                 (5095650600, 22447849177),
                 (3624590, 55701859),
                 (254827980, 1726757629),
                 (3624590, 55701859),
                 (254827980, 1726757629),
                 (3624590, 55701859),
                 (6159830, 55701859),
                 (1725128064, 1726757629),
                 (239601120, 1726757629),
                 (1028288140, 5180272887),
                 (1028288140, 5180272887),
                 (479202240, 1726757629),
                 (1337772920, 5180272887),
                 (1337772920, 5180272887)],
                41),
 'bootstrap5': ((279713088, 284867483),
                [(('unc', 'cmi', 1, 1, 14), (1869751512, 284867483)),
                 (('unc', 'cmi', 1, 1, 31), (32550660, 284867483)),
                 (('unc', 'cmi', 1, 2, 4), (7144765056, 1424337415)),
                 (('unc', 'cmi', 1, 2, 5), (6982011756, 1424337415)),
                 (('unc', 'cmi', 1, 2, 12), (1141991136, 284867483)),
                 (('unc', 'cmi', 1, 2, 13), (1141991136, 284867483)),
                 (('unc', 'cmi', 1, 2, 29), (65101320, 284867483)),
                 (('unc', 'cmi', 2147483649, 2, 5), (32550660, 284867483)),
                 (('unc', 'cmi', 153, 1, 24), (32550660, 284867483)),
                 (('inv', 0), (6681227, 284867483)),
                 (('inv', 4), (72334800, 284867483)),
                 (('br', 2, 5), (58563648, 284867483)),
                 (('br', 2, 6), (58563648, 284867483)),
                 (('br', 3, 28), (70424640, 284867483)),
                 (('br', 4, 28), (18299520, 284867483))],
                [(4513372615, 81472100138),
                 (534868700, 3133542313),
                 (534868700, 3133542313),
                 (10800148565, 40736050069),
                 (880307300, 3133542313),
                 (665097440, 3133542313),
                 (72302380, 284867483),
                 (4513372615, 81472100138),
                 (4513372615, 81472100138),
                 (534868700, 3133542313),
                 (534868700, 3133542313),
                 (10800148565, 40736050069),
                 (10800148565, 40736050069),
                 (867493090, 3133542313),
                 (867493090, 3133542313),
                 (665097440, 3133542313),
                 (72302380, 284867483),
                 (677911650, 3133542313),
                 (827924995, 3703277279),
                 (867493090, 3133542313),
                 (867493090, 3133542313),
                 (52432755389, 1059137301794),
                 (52432755389, 1059137301794),
                 (493918280, 3133542313),
                 (493918280, 3133542313),
                 (55575710, 284867483),
                 (8408234755, 40736050069),
                 (8408234755, 40736050069),
                 (107529260, 3133542313),
                 (440153650, 3133542313),
                 (107529260, 3133542313),
                 (440153650, 3133542313),
                 (107529260, 3133542313),
                 (591127410, 3133542313),
                 (279713088, 284867483),
                 (38849040, 284867483),
                 (55575710, 284867483),
                 (55575710, 284867483),
                 (77698080, 284867483),
                 (72302380, 284867483),
                 (72302380, 284867483)],
                41),
 'standalone-XXXXXX': ((5537, 673),
                       [(('cmi', 2147483649, 1, 34), (6840, 27593)),
                        (('cmi', 9223372036854775809, 1, 6), (6840, 27593)),
                        (('cmi', 105, 9, 49), (1888, 27593)),
                        (('cmi', 422214612549633, 1, 15), (6840, 27593)),
                        (('cmi', 160469001, 5, 36), (12384, 27593)),
                        (('cmi', 2165840001, 1, 35), (1888, 27593)),
                        (('cmi', 106991625, 5, 33), (256, 673)),
                        (('cmi', 29719801815367785, 1, 9), (256, 673)),
                        (('move', ('XX', (1, 3)), ('XX', (1, 3)), Fraction(36, 5)), (10735, 27593)),
                        (('move', ('XX', (9, 1)), ('XX', (9, 1)), Fraction(36, 5)), (8940, 27593)),
                        (('move', ('XXX', (1, 7)), ('XXX', (1, 7)), Fraction(36, 5)), (950, 27593)),
                        (('move', ('XXX', (105, 1)), ('XXX', (105, 1)), Fraction(36, 5)), (1720, 27593)),
                        (('cyclic', ('XXXX', (36873, 5)), 3, Fraction(7, 1), Fraction(6, 1)), (128, 673))],
                       [(5537, 673),
                        (1623, 673),
                        (2296, 673),
                        (4299, 673),
                        (2676, 673),
                        (4840, 673),
                        (2866, 673),
                        (6112, 673),
                        (5059, 673),
                        (5249, 673),
                        (6975, 673),
                        (7925, 673),
                        (3056, 673),
                        (153112, 15479),
                        (5249, 673),
                        (5468, 673),
                        (7384, 673),
                        (5497, 673),
                        (7223, 673),
                        (7632, 673),
                        (8788, 673),
                        (194811, 15479),
                        (3246, 673),
                        (6975, 673),
                        (165555, 15479),
                        (8788, 673),
                        (9738, 673)],
                       27),
 'literature-XXXXXX': ((456734552347, 79060450955),
                       [(('cmi', 2147483649, 1, 2), (3840988018560000000, 16719125398026138827)),
                        (('cmi', 9223372036854775809, 1, 6), (3840988018560000000, 16719125398026138827)),
                        (('cmi', 38505, 17, 33), (6828123270759218, 16719125398026138827)),
                        (('cmi', 160469001, 5, 36), (7117393232150759218, 16719125398026138827)),
                        (('cmi', 106991625, 5, 33), (6744180382, 15812090191)),
                        (('cmi', 29719801815367785, 1, 9), (6744180382, 15812090191)),
                        (('move', ('XX', (1, 3)), ('XX', (1, 3)), Fraction(857363397, 200000000)),
                         (6209482027840000000, 16719125398026138827)),
                        (('move', ('XX', (9, 1)), ('XX', (9, 1)), Fraction(857363397, 200000000)),
                         (4386227913240000000, 16719125398026138827)),
                        (('move', ('XXX', (1, 7)), ('XXX', (1, 7)), Fraction(857363397, 200000000)),
                         (896000000000000000, 16719125398026138827)),
                        (('move', ('XXX', (105, 1)), ('XXX', (105, 1)), Fraction(857363397, 200000000)),
                         (1661890717600000000, 16719125398026138827)),
                        (('cyclic', ('XXXX', (36873, 5)), 3, Fraction(4, 1), Fraction(18, 5)), (3372090191, 15812090191))],
                       [(456734552347, 79060450955),
                        (38212090191, 15812090191),
                        (54024180382, 15812090191),
                        (101196270573, 15812090191),
                        (62984180382, 15812090191),
                        (227164631337, 31624180382),
                        (67464180382, 15812090191),
                        (143888360764, 15812090191),
                        (119116270573, 15812090191),
                        (123596270573, 15812090191),
                        (164180450955, 15812090191),
                        (186580450955, 15812090191),
                        (71944180382, 15812090191),
                        (1211119445050632151, 122121136681985716),
                        (123596270573, 15812090191),
                        (258260450955, 31624180382),
                        (348388811719, 31624180382),
                        (258260450955, 31624180382),
                        (339428811719, 31624180382),
                        (179728360764, 15812090191),
                        (206872541146, 15812090191),
                        (1540842240612617867, 122121136681985716),
                        (76424180382, 15812090191),
                        (164180450955, 15812090191),
                        (1306780289871625009, 122121136681985716),
                        (206872541146, 15812090191),
                        (229272541146, 15812090191)],
                       27),
 'standalone-XXXYYY': ((7790427, 887735),
                       [(('cmi', 129, 9, 50), (2437, 177547)),
                        (('cmi', 32769, 1, 50), (4874, 177547)),
                        (('cmi', 32769, 19, 37), (7311, 355094)),
                        (('cmi', 134217729, 9, 46), (14622, 177547)),
                        (('cmi', 2147483649, 1, 34), (3970293, 28585067)),
                        (('cmi', 2147483649, 9, 46), (12185, 177547)),
                        (('cmi', 72057594037927937, 9, 18), (2437, 177547)),
                        (('cmi', 144115188075855873, 11, 21), (2437, 355094)),
                        (('cmi', 576460752303423489, 8, 16), (5539721, 28585067)),
                        (('cmi', 576460752303423489, 8, 20), (9748, 177547)),
                        (('cmi', 576460752303423489, 9, 14), (7311, 177547)),
                        (('cmi', 9223372036854775809, 1, 2), (128406, 1242829)),
                        (('cmi', 9223372036854775809, 1, 6), (2379544, 28585067)),
                        (('cmi', 9223372036854775809, 8, 15), (2379544, 28585067)),
                        (('cmi', 9223372036854775809, 8, 16), (77229, 1242829)),
                        (('cmi', 9223372036854775809, 9, 14), (19496, 177547)),
                        (('cmi', 1545, 17, 37), (6885594, 28585067)),
                        (('cmi', 671088705, 2, 40), (2437, 177547)),
                        (('cmi', 648518346341351433, 9, 20), (9748, 177547)),
                        (('cmi', 6273, 1, 51), (9748, 177547)),
                        (('cmi', 2164260993, 9, 34), (9748, 177547)),
                        (('cmi', 402653313, 8, 33), (7311, 177547)),
                        (('cmi', 16908801, 3, 37), (6885594, 28585067)),
                        (('cmi', 72057602661416961, 7, 8), (9748, 177547)),
                        (('cmi', 144115205389942785, 2, 12), (14622, 177547)),
                        (('cmi', 576460823170383873, 1, 4), (5539721, 28585067)),
                        (('cmi', 136331265, 5, 38), (9748, 177547)),
                        (('cmi', 37781505, 2, 33), (12185, 177547)),
                        (('cmi', 144115222502703105, 7, 8), (2437, 177547)),
                        (('cmi', 576460890816118785, 1, 2), (4874, 177547)),
                        (('cmi', 576460890816118785, 5, 8), (2437, 177547)),
                        (('cmi', 576461302327672833, 7, 8), (4874, 177547)),
                        (('cmi', 290271203950593, 5, 11), (7311, 177547)),
                        (('cmi', 567348134150145, 1, 6), (9748, 177547)),
                        (('cmi', 567348134150145, 10, 13), (4874, 177547)),
                        (('cmi', 633320845082625, 1, 2), (7311, 177547)),
                        (('cmi', 633320845082625, 8, 15), (4874, 177547)),
                        (('cmi', 2286985259515905, 1, 6), (7311, 177547)),
                        (('cmi', 2286985259515905, 3, 8), (7311, 177547)),
                        (('cmi', 38505, 17, 33), (286955, 2485658)),
                        (('cmi', 1761607785, 9, 33), (2126986, 28585067)),
                        (('cmi', 2182359105, 1, 34), (6885594, 28585067)),
                        (('cmi', 157310985, 4, 33), (1689, 177547)),
                        (('cmi', 2543170546040841, 9, 12), (2126986, 28585067)),
                        (('cmi', 1695447081025545, 9, 12), (1689, 177547)),
                        (('cmi', 2638829517275145, 9, 12), (24370, 177547)),
                        (('cmi', 1794405392449545, 9, 12), (9748, 177547)),
                        (('cmi', 144397771171037697, 3, 5), (286955, 2485658)),
                        (('cmi', 576744443517077505, 3, 6), (6885594, 28585067)),
                        (('cmi', 576777687071197185, 2, 7), (9748, 177547)),
                        (('cmi', 435037583431435785, 1, 5), (1689, 177547)),
                        (('cmi', 2887955424181649985, 1, 2), (1689, 177547)),
                        (('move', ('YY', (1, 3)), ('XX', (1, 3)), Fraction(41, 5)), (8682658, 28585067)),
                        (('move', ('YY', (9, 1)), ('XX', (9, 1)), Fraction(41, 5)), (4253972, 28585067)),
                        (('move', ('XY', (1, 3)), ('XY', (1, 3)), Fraction(36, 5)), (53031, 1242829)),
                        (('move', ('XY', (9, 1)), ('XY', (9, 1)), Fraction(36, 5)), (248438, 1242829)),
                        (('move', ('XYY', (1, 7)), ('XXY', (1, 7)), Fraction(41, 5)), (1539945, 28585067)),
                        (('move', ('XYY', (105, 1)), ('XXY', (105, 1)), Fraction(41, 5)), (1802135, 28585067)),
                        (('cyclic', ('XXYY', (36873, 5)), 3, Fraction(41, 5), Fraction(28, 5)), (436, 4129)),
                        (('cyclic', ('XXYY', (33825, 3)), 3, Fraction(49, 10), Fraction(73, 10)), (14622, 177547))],
                       [(7790427, 887735),
                        (186062423, 81671620),
                        (135311463, 40835810),
                        (515047389, 81671620),
                        (320975989, 81671620),
                        (205113389, 81671620),
                        (6027381, 1775470),
                        (513566147, 81671620),
                        (318483743, 81671620),
                        (287665859, 40835810),
                        (144392621, 20417905),
                        (34437593, 8167162),
                        (367270369, 40835810),
                        (152155233, 40835810),
                        (531606109, 81671620),
                        (147935933, 20417905),
                        (629236061, 81671620),
                        (335512701, 81671620),
                        (25395403, 3550940),
                        (158550191, 20417905),
                        (147683182, 20417905),
                        (418162953, 40835810),
                        (7644441, 1775470),
                        (152496614, 20417905),
                        (126365649, 16334324),
                        (375541, 41290),
                        (850830473, 81671620),
                        (14941097, 1899340),
                        (829687447, 81671620),
                        (614597741, 81671620),
                        (954034087, 81671620),
                        (367775871, 81671620),
                        (813940919, 81671620),
                        (812939061, 81671620),
                        (831034763, 81671620),
                        (113833455, 16334324),
                        (3561857, 474835),
                        (632637703, 81671620),
                        (326318001, 40835810),
                        (648857203, 81671620),
                        (14540337, 1775470),
                        (867859431, 81671620),
                        (90407723, 8167162),
                        (7312198, 887735),
                        (9692657, 887735),
                        (459796937, 40835810),
                        (4066927, 355094),
                        (274648656, 20417905),
                        (372062863, 81671620),
                        (304694817, 40835810),
                        (659496129, 81671620),
                        (15151923, 1775470),
                        (169343281, 16334324),
                        (1949615, 177547),
                        (10213914, 887735),
                        (189216923, 40835810),
                        (313507707, 40835810),
                        (325614861, 40835810),
                        (29440083, 3550940),
                        (7460321, 887735),
                        (385310331, 40835810),
                        (212809908, 20417905),
                        (444742839, 40835810),
                        (20087513, 1775470),
                        (1949615, 177547),
                        (19034717, 1775470),
                        (642685789, 81671620),
                        (910316463, 81671620),
                        (444237337, 40835810),
                        (972074049, 81671620),
                        (270021106, 20417905),
                        (384804829, 81671620),
                        (27962913, 3550940),
                        (14540337, 1775470),
                        (29440083, 3550940),
                        (841741483, 81671620),
                        (830979023, 81671620),
                        (911327467, 81671620),
                        (452544117, 40835810),
                        (1949615, 177547),
                        (829958873, 81671620),
                        (91858287, 8167162),
                        (266821411, 20417905),
                        (7533031, 887735),
                        (1949615, 177547),
                        (267074162, 20417905),
                        (104319487, 8167162),
                        (162264193, 20417905),
                        (53953671, 4083581),
                        (274901407, 20417905),
                        (260548253, 20417905),
                        (262632028, 20417905),
                        (4251911, 887735),
                        (222535816, 20417905),
                        (447487107, 40835810),
                        (429966673, 40835810),
                        (883467183, 81671620),
                        (9692657, 887735),
                        (1071768229, 81671620),
                        (427930103, 40835810),
                        (448840143, 40835810),
                        (11846402, 887735),
                        (221777563, 20417905),
                        (12755733, 887735)],
                       104),
 'literature-XXXYYY': ((1032616484658480431809631069, 168346959031151334879576710),
                       [(('cmi', 129, 9, 50), (1843366964747224861573431, 67338783612460533951830684)),
                        (('cmi', 32769, 3, 52), (637445991908659754695327, 33669391806230266975915342)),
                        (('cmi', 32769, 19, 37), (1694648737654927209155161, 67338783612460533951830684)),
                        (('cmi', 33554433, 8, 47), (1240406478327942308134379, 33669391806230266975915342)),
                        (('cmi', 134217729, 9, 46), (2872639375447295908770363, 33669391806230266975915342)),
                        (('cmi', 2147483649, 1, 34), (18063379821043550828537097502197, 130019002835827435704339769450196)),
                        (('cmi', 2147483649, 9, 46), (1769007851201076035364296, 16834695903115133487957671)),
                        (('cmi', 72057594037927937, 9, 22), (637445991908659754695327, 67338783612460533951830684)),
                        (('cmi', 144115188075855873, 10, 20), (816116448559676800317992, 16834695903115133487957671)),
                        (('cmi', 144115188075855873, 11, 21), (966856570164497438677755, 67338783612460533951830684)),
                        (('cmi', 576460752303423489, 8, 20), (27643381405358267786335951607801, 130019002835827435704339769450196)),
                        (('cmi', 576460752303423489, 9, 14), (802151281036578596686541, 16834695903115133487957671)),
                        (('cmi', 9223372036854775809, 1, 2), (1361516286412569861211785, 16834695903115133487957671)),
                        (('cmi', 9223372036854775809, 1, 6), (12807885025638676569398173220797, 130019002835827435704339769450196)),
                        (('cmi', 9223372036854775809, 8, 15), (10479469898783491128300899333621, 130019002835827435704339769450196)),
                        (('cmi', 9223372036854775809, 8, 16), (1375481453935668064843236, 16834695903115133487957671)),
                        (('cmi', 9223372036854775809, 9, 14), (1541886721537583584853905, 16834695903115133487957671)),
                        (('cmi', 1545, 17, 33), (78618807062977042577554604067823, 390057008507482307113019308350588)),
                        (('cmi', 671088705, 2, 40), (802151281036578596686541, 16834695903115133487957671)),
                        (('cmi', 648518346341351433, 9, 20), (1541886721537583584853905, 33669391806230266975915342)),
                        (('cmi', 6273, 1, 51), (1541886721537583584853905, 33669391806230266975915342)),
                        (('cmi', 2164260993, 9, 34), (1541886721537583584853905, 33669391806230266975915342)),
                        (('cmi', 402653313, 8, 33), (1843366964747224861573431, 67338783612460533951830684)),
                        (('cmi', 16908801, 3, 5), (78618807062977042577554604067823, 390057008507482307113019308350588)),
                        (('cmi', 135299073, 4, 33), (4504872272566649509406347, 33669391806230266975915342)),
                        (('cmi', 72057602661416961, 7, 8), (1541886721537583584853905, 33669391806230266975915342)),
                        (('cmi', 576460823170383873, 1, 4), (5457194660311178029231617538613, 130019002835827435704339769450196)),
                        (('cmi', 576460823170383873, 4, 8), (40249566566090640585641431571385, 130019002835827435704339769450196)),
                        (('cmi', 136331265, 5, 38), (1541886721537583584853905, 33669391806230266975915342)),
                        (('cmi', 37781505, 2, 33), (1769007851201076035364296, 16834695903115133487957671)),
                        (('cmi', 144115222502703105, 7, 8), (802151281036578596686541, 16834695903115133487957671)),
                        (('cmi', 72057628531884033, 1, 12), (637445991908659754695327, 67338783612460533951830684)),
                        (('cmi', 576460890816118785, 5, 6), (2997471056518443125808717, 67338783612460533951830684)),
                        (('cmi', 576460890816118785, 5, 8), (211134067627871260937447, 67338783612460533951830684)),
                        (('cmi', 576461302327672833, 1, 8), (637445991908659754695327, 33669391806230266975915342)),
                        (('cmi', 290271203950593, 5, 11), (1467527607991434758644770, 16834695903115133487957671)),
                        (('cmi', 567348134150145, 1, 6), (1541886721537583584853905, 33669391806230266975915342)),
                        (('cmi', 567348134150145, 10, 13), (665376326954856161958229, 16834695903115133487957671)),
                        (('cmi', 633320845082625, 1, 2), (2872639375447295908770363, 67338783612460533951830684)),
                        (('cmi', 633320845082625, 1, 6), (2997471056518443125808717, 67338783612460533951830684)),
                        (('cmi', 633320845082625, 8, 15), (1843366964747224861573431, 33669391806230266975915342)),
                        (('cmi', 2286985259515905, 1, 6), (2872639375447295908770363, 67338783612460533951830684)),
                        (('cmi', 2286985259515905, 3, 8), (2872639375447295908770363, 67338783612460533951830684)),
                        (('cmi', 38505, 17, 33), (6756254322226810993591283, 67338783612460533951830684)),
                        (('cmi', 1761607785, 9, 33), (18210806844606002320889231352331, 390057008507482307113019308350588)),
                        (('cmi', 2543170546040841, 9, 12), (18210806844606002320889231352331, 390057008507482307113019308350588)),
                        (('cmi', 2638829517275145, 9, 12), (7411997153503322619432985, 33669391806230266975915342)),
                        (('cmi', 1794405392449545, 9, 12), (1541886721537583584853905, 33669391806230266975915342)),
                        (('cmi', 144397771171037697, 3, 5), (6756254322226810993591283, 67338783612460533951830684)),
                        (('cmi', 576777687071197185, 2, 7), (1541886721537583584853905, 33669391806230266975915342)),
                        (('move', ('YY', (1, 3)), ('XX', (1, 3)), Fraction(4792457, 1000000)),
                         (9996443106937357143873656900000, 32504750708956858926084942362549)),
                        (('move', ('YY', (9, 1)), ('XX', (9, 1)), Fraction(4792457, 1000000)),
                         (17786764524116826917040907400000, 97514252126870576778254827087647)),
                        (('move', ('XY', (9, 1)), ('XY', (9, 1)), Fraction(857363397, 200000000)),
                         (1841057187414994180000000, 16834695903115133487957671)),
                        (('move', ('XYY', (1, 7)), ('XXY', (1, 7)), Fraction(4792457, 1000000)),
                         (2938699324567640758862610500000, 32504750708956858926084942362549)),
                        (('move', ('XYY', (105, 1)), ('XXY', (105, 1)), Fraction(4792457, 1000000)),
                         (10462252898978472303307775500000, 97514252126870576778254827087647)),
                        (('cyclic', ('XXYY', (36873, 5)), 3, Fraction(4, 1), Fraction(18, 5)),
                         (5956412818522463078478173, 67338783612460533951830684)),
                        (('cyclic', ('XXYY', (33825, 3)), 3, Fraction(4, 1), Fraction(18, 5)),
                         (7713477396712963896152511, 67338783612460533951830684))],
                       [(1032616484658480431809631069, 168346959031151334879576710),
                        (81812957195406152217164863468873, 35459728046134755192092664395508),
                        (322335812659827546439742978418440, 97514252126870576778254827087647),
                        (75351929334865597937394116648851, 11819909348711585064030888131836),
                        (23259303987441338304787122052395, 5909954674355792532015444065918),
                        (87224590547318431459080296251043, 35459728046134755192092664395508),
                        (113920873395561461857409359, 33669391806230266975915342),
                        (222127021433364211269879932097667, 35459728046134755192092664395508),
                        (69115606367596039251037795896077, 17729864023067377596046332197754),
                        (249729664533327268602447848140955, 35459728046134755192092664395508),
                        (249931246040529133477567405487639, 35459728046134755192092664395508),
                        (149685189893183961068524134634367, 35459728046134755192092664395508),
                        (159870703206227889775516696508809, 17729864023067377596046332197754),
                        (363975196119202636117892453186623, 97514252126870576778254827087647),
                        (229600666007977458648482611862081, 35459728046134755192092664395508),
                        (706425482344526245045620791159270, 97514252126870576778254827087647),
                        (136903407660328243176246935667131, 17729864023067377596046332197754),
                        (36426214327451331470169567889142, 8864932011533688798023166098877),
                        (120411650472995418507960140, 16834695903115133487957671),
                        (275456019925635547452910875442057, 35459728046134755192092664395508),
                        (705891144045524015949786055095364, 97514252126870576778254827087647),
                        (362307818232072744150280915321981, 35459728046134755192092664395508),
                        (145046978548428473447409359, 33669391806230266975915342),
                        (265082816308484836349853367810933, 35459728046134755192092664395508),
                        (273806704076461473142952461028725, 35459728046134755192092664395508),
                        (305280841925594547500397393, 33669391806230266975915342),
                        (91657737536679581091681069331885, 8864932011533688798023166098877),
                        (139515244941541554825278289189353, 17729864023067377596046332197754),
                        (89975876285501626844043240991885, 8864932011533688798023166098877),
                        (266933713664860775534931339570949, 35459728046134755192092664395508),
                        (413427024820314765289884436088683, 35459728046134755192092664395508),
                        (39953638965429973077081384238591, 8864932011533688798023166098877),
                        (351654069043424932248173476777591, 35459728046134755192092664395508),
                        (351243224129584522064558285888671, 35459728046134755192092664395508),
                        (179946427572831805077524031171581, 17729864023067377596046332197754),
                        (82825573909478845315996796413265, 11819909348711585064030888131836),
                        (264878535189755628234772765016467, 35459728046134755192092664395508),
                        (274407358239474022913534019335363, 35459728046134755192092664395508),
                        (539200894228669560001092457, 67338783612460533951830684),
                        (281280348651074720521555140793139, 35459728046134755192092664395508),
                        (552252850337727887700069305, 67338783612460533951830684),
                        (187052297360665785872663478545977, 17729864023067377596046332197754),
                        (370790019676378892787050699, 33669391806230266975915342),
                        (556950979561884791430958259, 67338783612460533951830684),
                        (183306553116964090401503376, 16834695903115133487957671),
                        (756198249791645847703515415, 67338783612460533951830684),
                        (191595807078604155590804436, 16834695903115133487957671),
                        (1312601843088712734276245248351205, 97514252126870576778254827087647),
                        (13498063137373980997044230967301, 2954977337177896266007722032959),
                        (264676953682553763359653207669783, 35459728046134755192092664395508),
                        (71626033614424089257289814535780, 8864932011533688798023166098877),
                        (1668859259091888148507850629807061, 195028504253741153556509654175294),
                        (183688574858309877377387821865977, 17729864023067377596046332197754),
                        (739107365908695711106202193, 67338783612460533951830684),
                        (191595807078604155590804436, 16834695903115133487957671),
                        (164632479042410455825729494163195, 35459728046134755192092664395508),
                        (272556460883098083728456047575347, 35459728046134755192092664395508),
                        (282929664500248794831513555206471, 35459728046134755192092664395508),
                        (139760211350755277569500433, 16834695903115133487957671),
                        (141977494569355119057504380, 16834695903115133487957671),
                        (167344347780841137154119376273223, 17729864023067377596046332197754),
                        (338988509036253531846899240979944, 32504750708956858926084942362549),
                        (367204723969824786947727045, 33669391806230266975915342),
                        (761938388068993601887812681, 67338783612460533951830684),
                        (739107365908695711106202193, 67338783612460533951830684),
                        (722540516047273691965776977, 67338783612460533951830684),
                        (767771896193168919342202600339373, 97514252126870576778254827087647),
                        (187352563681588156281395747, 16834695903115133487957671),
                        (183210851216232651496289443, 16834695903115133487957671),
                        (420900669394928012668487115853097, 35459728046134755192092664395508),
                        (5141620343205049633255478961878789, 390057008507482307113019308350588),
                        (83644100218166569843464108359389, 17729864023067377596046332197754),
                        (530987871252148964828755135, 67338783612460533951830684),
                        (552252850337727887700069305, 67338783612460533951830684),
                        (139760211350755277569500433, 16834695903115133487957671),
                        (91841624930069214383412685526894, 8864932011533688798023166098877),
                        (358716868704197769443160965653085, 35459728046134755192092664395508),
                        (187352563681588156281395747, 16834695903115133487957671),
                        (370790019676378892787050699, 33669391806230266975915342),
                        (737541322833976743195905875, 67338783612460533951830684),
                        (359127713618038179626776156542005, 35459728046134755192092664395508),
                        (756198249791645847703515415, 67338783612460533951830684),
                        (219255274841623592598136012, 16834695903115133487957671),
                        (286308417766803777716933293, 33669391806230266975915342),
                        (739107365908695711106202193, 67338783612460533951830684),
                        (219255274841623592598136012, 16834695903115133487957671),
                        (861355243394771606389635721, 67338783612460533951830684),
                        (3100300520105825199841996349468905, 390057008507482307113019308350588),
                        (443797366613472759306664479, 33669391806230266975915342),
                        (1312067504789710505180410512287299, 97514252126870576778254827087647),
                        (427878060140457723760614939, 33669391806230266975915342),
                        (861355243394771606389635721, 67338783612460533951830684),
                        (322727150176999856715275803, 67338783612460533951830684),
                        (2143401154727431787613568152483823, 195028504253741153556509654175294),
                        (734792044287464562996168971, 67338783612460533951830684),
                        (351481185314287716948585427, 33669391806230266975915342),
                        (181710259580427006638068913, 16834695903115133487957671),
                        (734409236684538807375313239, 67338783612460533951830684),
                        (887988826114060230664563421, 67338783612460533951830684),
                        (351481185314287716948585427, 33669391806230266975915342),
                        (369223976601659924876754381, 33669391806230266975915342),
                        (895804453395969023212651315, 67338783612460533951830684),
                        (736882121383711648363353295, 67338783612460533951830684),
                        (240754444767993584644482051, 16834695903115133487957671)],
                       104)}

# fmt: on


def liao_primary_ray():
    """Normalized rank corrections e(V) for the four-exchangeable-copy primary equalities."""
    model = Model("XXXX")
    values = {
        span(b): F(v)
        for b, v in [
            ([3], 1),
            ([3, 5], "23/16"),
            ([7], "23/16"),
            ([7, 11], 2),
            ([15], "15/8"),
            ([3, 5, 9], "15/8"),
        ]
    }
    keys = sorted(set().union(*(row.keys() for _, row in model.rows)))
    h = {k: 4 * dimension(k) + values.get(k, 0) for k in keys}
    assert all(row_dot(row, h) >= 0 for _, row in model.rows)
    ent = lambda forms: row_dot(model.H(span(forms)), h)
    d = ent([3]) - ent([1])
    i = ent([3, 15]) + ent([5, 15]) - ent([3, 5, 15]) - ent([15])
    t = ent([15]) - ent([3])
    f = ent([3, 12, 5]) - ent([3, 12]) - (2 * ent([1]) - ent([3]))
    assert (d, i, t, f) == (1, F(1, 4), F(7, 8), F(7, 8))
    # The sharper fibre-first penalty cap destroys the putative terminal equality.
    assert 3 * i + F(1, 8) * (1 + f) == F(63, 64)
    return h


def elementary_identities():
    """Verify fibring, the cyclic conditional-copy expansion, and endpoint algebra."""
    # The four input types differ so the sole reduction is disjoint independence.
    m = Model("ABCD", full=False)
    A, B, C, D = 1, 2, 4, 8
    P, Q, R, S = A ^ B, C ^ D, A ^ C, A ^ B ^ C ^ D
    un = lambda v: (1, v)
    info = lin(
        (1, m.H(span([P, S]))),
        (1, m.H(span([R, S]))),
        (-1, m.H(span([S]))),
        (-1, m.H(span([P, R, S]))),
    )
    identity = lin(
        (1, m.d(un(P), un(Q))),
        (1, m.d((span([P]), A), (span([Q]), C))),
        (1, info),
        (-1, m.d(un(A), un(C))),
        (-1, m.d(un(B), un(D))),
    )
    assert not identity
    # In the next diagram the copy swap fixes C. Joint entropy conditional on
    # C adds. Every other entropy is kept as a formal coordinate.
    C, Z1, Z2 = 1, 2, 4

    def raw(*vs):
        s = span(vs)
        swap = lambda x: (x & 1) | ((x & 2) << 1) | ((x & 4) >> 1)
        return min(s, span(swap(x) for x in basis(s)))

    def H(*vs):
        k = raw(*vs)
        if k == 255:
            return {raw(C, Z1): 2, raw(C): -1}
        return {k: 1} if k != 1 else {}

    P = (Z1, Z2)
    Q = (C ^ Z1, C ^ Z2)
    U = Z1 ^ Z2
    t = sub(H(C, Z1), H(C))
    x = lin((1, H(Z1)), (1, H(C ^ Z1)), (-1, H(C, Z1)))
    sy = lin((1, H(Z1)), (1, H(C ^ Z1)), (-2, t))
    p2 = lin((1, H(C, U)), (-1, H(C)), (-1, t))
    pieces = [
        lin((2, H(Z1)), (-1, H(*P))),
        lin((2, H(C ^ Z1)), (-1, H(*Q))),
        lin((1, H(*P)), (1, H(*Q)), (-1, H(*P, *Q)), (-1, H(U))),
        lin((1, H(U)), (1, H(C)), (-1, H(C, U))),
    ]
    assert not sub(lin((1, x), (1, sy), (-1, p2)), add(*pieces))
    assert 14 * F(1, 16) < 1 and 24 * F(1, 8) == 3
    a = GENERAL
    w1, w2 = (a - 2) / (a - 1), 1 / (a - 1)
    assert w1 > 0 and w2 > 0 and w1 + w2 == 1 and w1 + (2 - a) * w2 == 0
    assert (1 + a) * w1 + (1 + 2 * a) * w2 == F(26760101096849, 3792457000000)
    # Coefficients of 1, eta and eta^2 in
    # (3-eta)(1-eta) - (6+eta)eta.
    assert (3, -3 - 1 - 6, 1 - 1) == (3, -10, 0)


def certify(verbose=True):
    elementary_identities()
    checked = {}
    for tag, rows, norm in datasets():
        (n, d), weights, primal_data, rank = CERTIFICATES[tag]
        upper = F(n, d)
        keys = sorted(set().union(*(row.keys() for _, row in rows), norm))
        lookup = dict(rows)
        target = lin((upper, norm), (-1, goal))
        assert all(lookup[name] == row for name, row in rows)
        total = {}
        for name, (u, v) in weights:
            weight = F(u, v)
            assert weight > 0 and name in lookup
            total = lin((1, total), (weight, lookup[name]))
        assert not sub(total, target), tag
        assert len(primal_data) == len(keys)
        primal = dict(zip(keys, [F(i, j) for i, j in primal_data]))
        assert row_dot(norm, primal) == 1 and primal[OBJ] == upper
        active = []
        index = {key: i for i, key in enumerate(keys)}
        for name, row in rows:
            val = row_dot(row, primal)
            assert val >= 0, (tag, name, val)
            if val == 0:
                active.append(({index[k]: v for k, v in row.items()}, 0))
        _, true_rank = solve_exact(
            [({index[k]: v for k, v in norm.items()}, 1)] + active, len(keys)
        )
        assert true_rank == rank == len(keys), tag
        checked[tag] = upper
        if verbose:
            print(
                f"{tag}  optimum {upper}  ({float(upper):.10f}), {len(weights)} multipliers, active rank {rank}/{len(keys)}"
            )
    rho = max(
        checked["bootstrap0"] / SELF_C,
        *[checked["bootstrap" + str(j)] for j in range(1, len(PROFILE) + 1)],
    )
    assert F(0) < rho < 1
    assert checked["bootstrap0"] + 1 == F(1810, 221)
    assert checked["literature-XXXYYY"] < F(7792457, 1000000)
    assert checked["literature-XXXXXX"] / 2 < F(1257363397, 400000000)
    liao_primary_ray()
    if verbose:
        print(
            "Four-copy primary ray, terminal slack 1/64, subgroup conversion and all contraction factors verified."
        )
    return checked


def kl_search(n, cap, extra, extract):
    """Explore smoothed KL comparison laws from Section 6 of the proof."""
    cyclic, diagonal, general = PUBLISHED_BRANCH, DIAG, GENERAL
    model = Boot(n, False)
    rows = list(model.rows)
    stateset = []
    fs = []
    seen = set()
    for t in range(1, cap + 1):
        for w, v in states(t):
            # exact permutation orbit of the flag (stabilisers on this small support).
            from itertools import permutations

            u = extend(w, v)
            orb = min(
                (place((w, v), perm)[0], extend(*place((w, v), perm)))
                for perm in permutations(range(t))
            )
            if (t, orb) in seen:
                continue
            seen.add((t, orb))
            fs.append((t, w, v))

    def conditional_space(w, v, r):
        seen = {w}
        todo = [w]
        for L in todo:
            yield L
            for z in range(1, 1 << r):
                j = extend(L, z)
                if j not in seen and not (j >> v) & 1:
                    seen.add(j)
                    todo.append(j)

    for i, (t, w, v) in enumerate(fs):
        p = {-(100 + i): 1}
        h = model.cond(w, v)
        ub = set()

        def push(name, row):
            key = tuple(sorted(row.items()))
            if key not in ub:
                rows.append((name, sub(row, p)))
                ub.add(key)

        for rep in bits(w):
            push(("direct", i, rep), sub(scale(model.H(span([rep ^ v])), 2), h))
        r = min(n, t + extra)
        for L in conditional_space(w, v, r):
            hv = model.cond(L, v)
            for j in range(r):
                K = sum(1 << z for z in bits(L) if not (z >> j) & 1)
                for shift in bits(L):
                    u = v ^ shift
                    if not ((u >> j) & 1):
                        continue
                    push(
                        ("KL", i, L, j, shift),
                        add(h, scale(sub(model.cond(K, u), hv), 2)),
                    )
        stateset.append(p)
    for i, (t, w, v) in enumerate(fs):
        for j, (u, z, k) in enumerate(fs[: i + 1]):
            if t + u > n:
                continue
            d = model.d((w, v), place((z, k), list(range(t, t + u))))
            c = diagonal if i == j else general
            rows.append(
                (
                    ("inv", i, j),
                    lin(
                        (c, d),
                        (F(1, 2), stateset[i]),
                        (F(1, 2), stateset[j]),
                        (-1, goal),
                    ),
                )
            )
        for k, bv in topsub(w):
            j = extend(k, v)
            l = extend(k, v ^ bv)
            top = extend(w, v)
            dx = lin(
                (1, model.H(j)), (1, model.H(l)), (-1, model.H(top)), (-1, model.H(k))
            )
            ds = lin(
                (2, model.H(w)),
                (1, model.H(j)),
                (1, model.H(l)),
                (-2, model.H(top)),
                (-2, model.H(k)),
            )
            rows.append(
                (
                    ("cyc", i, k),
                    lin((cyclic[0], dx), (cyclic[1], ds), (1, stateset[i]), (-1, goal)),
                )
            )
    _, result = numeric(rows, model.primary)
    print(
        f"KL search with {n} copies and {len(rows)} rows, numerical coefficient {-result.fun:.12f}"
    )
    if extract:
        supp = [i for i, z in enumerate(result.ineqlin.marginals) if z < -1e-9]
        gamma, dual = recover_dual(rows, model.primary, supp)
        print("Exact upper bound", gamma, "positive weights", dual)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--search",
        metavar="COPY_TYPES",
        help="optional floating-point discovery, e.g. XXXYYY",
    )
    parser.add_argument(
        "--cap", type=int, default=4, help="max coordinates per posterior in discovery"
    )
    parser.add_argument(
        "--no-cyclic",
        action="store_true",
        help="omit cyclic rows from numerical discovery",
    )
    parser.add_argument(
        "--extract",
        action="store_true",
        help="solve for and verify exact positive multipliers on the discovered support",
    )
    parser.add_argument(
        "--ray",
        metavar="NAME",
        choices=sorted(CERTIFICATES),
        help="print the stored rational primal with coordinate keys",
    )
    parser.add_argument(
        "--kl-search",
        type=int,
        choices=range(4, 9),
        metavar="N",
        help="optional KL-specific iid search, four to eight copies",
    )
    parser.add_argument(
        "--extra",
        type=int,
        choices=(0, 1, 2),
        default=1,
        help="additional coordinates allowed for the smoothed KL comparison",
    )
    args = parser.parse_args()
    if args.kl_search:
        if not (1 <= args.cap <= min(args.kl_search, 4)):
            parser.error("KL search accepts state caps one through four")
        kl_search(args.kl_search, args.cap, args.extra, args.extract)
        raise SystemExit(0)
    if args.search:
        if not (
            2 <= len(args.search) <= 8
            and set(args.search) <= set("XY")
            and args.search == "".join(sorted(args.search))
            and 1 <= args.cap <= len(args.search)
        ):
            parser.error(
                "use two through eight sorted X/Y labels and a valid state cap"
            )
        model, rows, keys, norm, result = explore(
            args.search, args.cap, cyclic=None if args.no_cyclic else PUBLISHED_BRANCH
        )
        if args.extract:
            support = [i for i, z in enumerate(result.ineqlin.marginals) if z < -1e-9]
            val, weights = recover_dual(rows, norm, support)
            print("Exact discovery bound", val, "positive weights", weights)
    elif args.ray:
        for name, rows, norm in datasets():
            if name == args.ray:
                keys = sorted(set().union(*(row.keys() for _, row in rows), norm))
                print(dict(zip(keys, (F(i, j) for i, j in CERTIFICATES[name][2]))))
                break
    else:
        certify()
