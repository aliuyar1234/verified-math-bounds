"""Exact binary-copy certificate replay. No numerical packages in verification."""

import argparse
import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from collections import Counter

xx, ss, goal = {-2: 1}, {-3: 1}, {-1: 1}


def lin(*terms):
    out = Counter()
    for k, row in terms:
        for i, v in row.items():
            out[i] += k * v
    return {i: v for i, v in out.items() if v}


ROOT = Path(__file__).resolve().parent


def indices(a):
    while a:
        b = a & -a
        yield b.bit_length() - 1
        a ^= b


@lru_cache(maxsize=300000)
def space(rows):
    basis = {}
    for value in rows:
        v = reduce(value, tuple(basis[k] for k in sorted(basis, reverse=True)))
        if v:
            k = v.bit_length() - 1
            for i, old in list(basis.items()):
                if old >> k & 1:
                    basis[i] ^= v
            basis[k] = v
    return tuple(basis[k] for k in sorted(basis, reverse=True))


def reduce(v, w):
    for r in w:
        if v >> (r.bit_length() - 1) & 1:
            v ^= r
    return v


def vectors(w):
    out = [0]
    for v in w:
        out += [v ^ t for t in out]
    return out


def join(w, *v):
    return space(w + tuple(v))


def supp(w):
    s = 0
    for v in w:
        s |= v
    return s


def parts(w):
    blocks = []
    for r in w:
        block = r
        other = []
        for b in blocks:
            if b & r:
                block |= b
            else:
                other.append(b)
        blocks = other + [block]
    return blocks


def remap(v, ii):
    return sum(1 << j for j, i in enumerate(ii) if v >> i & 1)


def orth(w, n):
    piv = {v.bit_length() - 1 for v in w}
    return space(
        tuple(
            (1 << j) | sum(1 << (v.bit_length() - 1) for v in w if v >> j & 1)
            for j in range(n)
            if j not in piv
        )
    )


@lru_cache(maxsize=250000)
def code_key(w, colors):
    """Classify a small binary row space up to color-preserving copy permutations."""
    ii = tuple(indices(supp(w)))
    bits = tuple(colors[i] for i in ii)
    W = tuple(remap(v, ii) for v in w)
    return compact_key(W, bits)


@lru_cache(maxsize=125000)
def compact_key(W, bits):
    n = len(bits)
    dual = 2 * len(W) > n
    cols = orth(W, n) if dual else W
    r = len(cols)
    if r >= 5:
        # Parallel coordinates have the same column in a generator matrix.
        # Series coordinates have the same column in a parity-check matrix.
        # Their colors record the complete expansion of every collapsed block.
        for side, code in [("parallel", W), ("series", orth(W, n))]:
            groups = {}
            for i in range(n):
                col = sum(1 << j for j, v in enumerate(code) if v >> i & 1)
                groups.setdefault(col, []).append(i)
            if all(len(g) == 1 for g in groups.values()):
                continue
            groups = list(groups.values())
            ii = tuple(g[0] for g in groups)
            small = space(tuple(remap(v, ii) for v in code))
            if side == "series":
                small = orth(small, len(groups))
            labels = tuple(
                bits[g[0]] if len(g) == 1 else repr((side, sorted(bits[i] for i in g)))
                for g in groups
            )
            return ("collapsed", n, side, compact_key(small, labels))
        return ("label", bits, W)
    palette = sorted(set(bits))
    k = len(palette)
    counts = [[0] * k for _ in range(1 << r)]
    for j, c in enumerate(bits):
        v = sum((1 << i) for i, a in enumerate(cols) if a >> j & 1)
        counts[v][palette.index(c)] += 1
    counts = tuple(map(tuple, counts))
    return (n, dual, r, tuple(palette), basis_histogram(counts))


@lru_cache(maxsize=150000)
def basis_histogram(counts):
    # Enumerate ordered bases of the coefficient-column space, pruning prefixes.
    order = len(counts)

    def walk(seq):
        if len(seq) == order:
            return tuple(counts[i] for i in seq)
        candidates = [
            (tuple(counts[z ^ i] for i in seq), z)
            for z in range(1, order)
            if z not in seq
        ]
        best = max(v for v, z in candidates)
        return max(
            walk(seq + tuple(z ^ i for i in seq)) for v, z in candidates if v == best
        )

    return walk((0,))


def add(*a):
    return lin(*[(1, x) for x in a])


def diff(a, b):
    return lin((1, a), (-1, b))


def times(k, a):
    return lin((k, a))


def flag(w, v):
    """Discard independent conditioning blocks that only supply known translates."""
    w = space(tuple(w))
    v = reduce(v, w)
    if not v:
        raise ValueError("the posterior has a determined output")
    keep = v
    for b in parts(w):
        if b & v:
            keep |= b
    return tuple(r for r in w if r & keep), v


def decode_f(f):
    return flag(tuple(f[0]), f[1])


def shifted(f, n):
    w, v = f
    return tuple(r << n for r in w), v << n


def hyperplanes(w):
    for m in range(1, 1 << len(w)):
        i = next(indices(m))
        yield (
            space(
                tuple(
                    v ^ (w[i] if m >> j & 1 else 0) for j, v in enumerate(w) if i != j
                )
            ),
            w[i],
        )


def intersection(w, z):
    # Recover kernel of a -> a modulo z while tracking the original vector.
    piv = {}
    common = []
    for a in w:
        b = reduce(a, z)
        while b:
            k = b.bit_length() - 1
            if k not in piv:
                piv[k] = (b, a)
                break
            c, t = piv[k]
            b ^= c
            a ^= t
        else:
            common.append(a)
    return space(tuple(common))


def pair_mask(v):
    mask = 0
    for i in indices(v):
        mask |= 1 << (i // 2)
    return mask


def paired_blocks(w):
    masks = parts(space(tuple(w)))
    result = []
    for b in masks:
        b = pair_mask(b)
        other = []
        for t in result:
            if b & t:
                b |= t
            else:
                other.append(t)
        result = other + [b]
    return result


@lru_cache(maxsize=50000)
def pair_key(w, v=None):
    from itertools import permutations

    used = tuple(indices(pair_mask(supp(w) | (v or 0))))
    n = len(used)
    assert n <= 6
    best = None
    for perm in permutations(used):
        for flips in range(1 << n):
            def transform(a):
                out = 0
                for j, i in enumerate(perm):
                    pair = (a >> (2 * i)) & 3
                    if flips >> j & 1:
                        pair ^= pair >> 1
                    out |= pair << (2 * j)
                return out

            z = space(tuple(transform(a) for a in w))
            key = z if v is None else (z, reduce(transform(v), z))
            if best is None or key < best:
                best = key
    return best


@lru_cache(maxsize=1)
def cluster_permutations():
    from itertools import product
    permutations = []
    for exchange, s0, s1, f0, f1 in product(range(2), range(2), range(2), range(4), range(4)):
        table = []
        for v in range(64):
            image = 0
            for j in range(2):
                block = (v >> (3*j)) & 7
                c, a, b = block & 1, (block >> 1) & 1, block >> 2
                flip = (f0,f1)[j]
                c ^= (a & (flip & 1)) ^ (b & (flip >> 1))
                if (s0,s1)[j]:
                    a,b = b,a
                image |= (c | a << 1 | b << 2) << (3*(j ^ exchange))
            table.append(image)
        permutations.append(tuple(table))
    return permutations


@lru_cache(maxsize=2048)
def cluster_key(w):
    return min(space(tuple(table[v] for v in w)) for table in cluster_permutations())


class Diagram:
    def __init__(self, mode):
        self.mode = mode
        self.symbols = {}
        self.colors = ("X",) * 256
        self.ref = mode in ("one", "two", "symrec", "tworec")
        self.kl = mode == "kl"
        if mode in ("two", "gen", "tworec"):
            self.colors = tuple("XY"[i % 2] for i in range(256))
        self.special = ("C",) + self.colors
        self.tilt = F(1, 2)
        if mode in ("symrec", "tworec"):
            self.transfer = Diagram("kl")
            self.transfer.symbols = self.symbols
            self.transfer.H = self.H
            self.reference_cap = None
            self.pair_cap = None

    def var(self, k):
        if k not in self.symbols:
            self.symbols[k] = len(self.symbols) + 1
        return {self.symbols[k]: 1}

    @lru_cache(maxsize=60000)
    def H(self, w):
        w = space(w)
        out = []
        for b in parts(w):
            z = tuple(v for v in w if v & b)
            if self.ref or b.bit_count() > 1:
                key = code_key(z, self.colors)
                if self.mode in ("gen", "two", "tworec"):
                    swapped = tuple("Y" if c == "X" else "X" for c in self.colors)
                    key = min(key, code_key(z, swapped), key=repr)
                out.append(self.var(("H", key)))
        return add(*out)

    @lru_cache(maxsize=60000)
    def U(self, w):
        assert self.mode == "inner"
        w = space(w)
        p = space(tuple(v >> 1 for v in w))
        if not w:
            return {}
        if 1 in w:
            return add(diff(ss, xx), self.H(p))
        if len(w) == 1 and (w[0] >> 1).bit_count() == 1:
            return times(F(1, 2), ss)
        # On the symmetrized product triple each posterior is invariant under
        # its label C. Independent flips remove the C-bit of every row.
        return self.var(("U", code_key(p, self.colors)))

    @lru_cache(maxsize=100000)
    def h(self, f):
        w, v = f
        return diff(self.H(join(w, v)), self.H(w))

    @lru_cache(maxsize=100000)
    def R(self, f):
        w, v = flag(*f)
        if not w and v.bit_count() == 1:
            return {}
        if self.ref:
            raise ValueError("exact reference states use explicit distances")
        # Mark the output coset by adding a new distinguished column to its row.
        enc = space(tuple(a << 1 for a in w) + ((v << 1) | 1,))
        key = code_key(enc, self.special)
        if self.mode == "gen":
            swapped = ("C",) + tuple("Y" if c == "X" else "X" for c in self.colors)
            key = min(key, code_key(enc, swapped), key=repr)
        return self.var(("R", key))

    def hu(self, w, v):
        return diff(self.U(join(w, v)), self.U(w))

    @lru_cache(maxsize=60000)
    def RU(self, w, v):
        assert self.mode == "inner" and reduce(v, w)
        if 1 in w:
            return self.R((space(tuple(t >> 1 for t in w)), v >> 1))

        def encode(w, v):
            z = space(tuple(a << 1 for a in w) + ((v << 1) | 1,))
            return code_key(z, ("mark",) + self.special)

        p = space(tuple(t >> 1 for t in w))
        bare = tuple(t << 1 for t in p)
        # If the output projects into p, it differs from C by observations.
        # Otherwise a linear functional can remove the label from W and v.
        u = 1 if not reduce(v >> 1, p) else (v >> 1) << 1
        return self.var(("RU", encode(bare, u)))

    @lru_cache(maxsize=55000)
    def PH(self, w):
        assert self.mode == "inner"
        w = space(w)
        terms = []
        for b in paired_blocks(w):
            z = tuple(r for r in w if pair_mask(r) & b)
            if b.bit_count() == 1:
                idx = next(indices(b))
                terms.append(self.U(tuple(r >> (2 * idx) for r in z)))
            else:
                terms.append(self.var(("PH", pair_key(z))))
        return add(*terms)

    def ph(self, w, v):
        return diff(self.PH(join(w, v)), self.PH(w))

    @lru_cache(maxsize=40000)
    def PR(self, w, v):
        w = space(w)
        v = reduce(v, w)
        assert v
        used = pair_mask(v)
        for b in paired_blocks(w):
            if b & used:
                used |= b
        z = tuple(r for r in w if pair_mask(r) & used)
        if used.bit_count() == 1:
            i = 2 * next(indices(used))
            return self.RU(tuple(r >> i for r in z), v >> i)
        return self.var(("PR", pair_key(z, v)))

    def pcost(self, f):
        return diff(self.PR(*f), self.ph(*f))

    def pd(self, f, g):
        w, v = f
        z, u = g
        assert not (pair_mask(supp(w) | v) & pair_mask(supp(z) | u))
        base = space(w + z)
        return lin(
            (1, self.ph(base, v ^ u)),
            (-F(1, 2), self.ph(w, v)),
            (-F(1, 2), self.ph(z, u)),
        )

    def reference_key(self, kind, enc):
        direct = (kind, code_key(enc, self.special))
        if self.mode != "tworec":
            return direct
        swapped = ("C",) + tuple("Y" if col == "X" else "X" for col in self.colors)
        reverse = ("Y" if kind == "X" else "X", code_key(enc, swapped))
        return min(direct, reverse, key=repr)

    def Jref(self, kind, f):
        w, v = flag(*f)
        if not w and v.bit_count() == 1 and self.colors[next(indices(v))] == kind:
            return {}
        enc = space(tuple(a << 1 for a in w) + ((v << 1) | 1,))
        return self.var(("projection", *self.reference_key(kind, enc)))

    def proxy(self, kind, f):
        w, v = flag(*f)
        enc = space(tuple(a << 1 for a in w) + ((v << 1) | 1,))
        return self.var(("proxy", *self.reference_key(kind, enc)))

    def distance(self, f, g):
        w, v = f
        z, u = g
        assert not ((supp(w) | v) & (supp(z) | u))
        base = space(w + z)
        return lin(
            (1, self.H(join(base, v ^ u))),
            (-1, self.H(base)),
            (-F(1, 2), self.h(f)),
            (-F(1, 2), self.h(g)),
        )

    def reference(self, f):
        used = supp(f[0]) | f[1]
        kinds = sorted(set(self.colors))
        ds = []
        for k in kinds:
            j = next(
                i for i, c in enumerate(self.colors) if c == k and not used >> i & 1
            )
            ds.append(self.distance(f, ((), 1 << j)))
        return times(F(2, len(kinds)), add(*ds))

    def cost(self, f):
        if self.ref:
            return self.reference(f)
        if self.kl:
            return times(
                1 / (2 * max(self.tilt, 1 - self.tilt)),
                add(times(2, self.R(f)), times(2 * self.tilt, self.h(f))),
            )
        return diff(self.R(f), self.h(f))

    def cyclic(self, H, w, v, k):
        assert (
            len(w) == len(k) + 1 and all(reduce(a, w) == 0 for a in k) and reduce(v, w)
        )
        b = next(t for t in w if reduce(t, k))
        sides = add(H(join(k, v)), H(join(k, v ^ b)))
        top = H(join(w, v))
        x = lin((1, sides), (-1, top), (-1, H(k)))
        s = lin((2, H(w)), (1, sides), (-2, top), (-2, H(k)))
        return x, s

    def cluster_entropy(self, w):
        assert self.mode == "inner"
        w = space(tuple(w))
        assert not supp(w) >> 6
        if all(not (r & 7) or not (r & 56) for r in w):
            return add(self.U(tuple(r for r in w if r & 7)),
                       self.U(tuple(r >> 3 for r in w if r & 56)))
        return self.var(("cluster",cluster_key(w)))

    def substituted_inequality(self, input_flag, name):
        # Independent labelled copies of the input flag become the scalar sources.
        f = decode_f(input_flag)
        assert name[0] in ("minor", "column_gain", "pos", "direct", "sub",
                           "channel_loss", "triangle", "noise_gain", "series_gain", "fiberpos")
        width = (supp(f[0]) | f[1]).bit_length()
        if self.mode in ("gen", "two", "tworec"):
            width += width % 2

        def lift(rows, output=0):
            active = tuple(indices(supp(rows) | output))
            copies = {j: shifted(f, width*j) for j in active}
            labels = space(tuple(t for z,u in copies.values() for t in z))
            def vector(r):
                return sum(copies[j][1] for j in indices(r))
            return labels, space(labels + tuple(vector(r) for r in rows)), vector(output)

        def entropy(w):
            w = space(tuple(w))
            labels, top, _ = lift(w)
            return lin((1,self.H(top)), (-1,self.H(labels)), (-len(w),self.h(f)))

        def potential(g):
            _, w, v = lift(*g)
            def value(state):
                if self.kl or self.ref:
                    return add(self.cost(state), self.h(state))
                return self.R(state)
            return diff(value((w,v)),value(f))

        child = Diagram("outer")
        child.H, child.R = entropy, potential
        return child.row(name,F(0),[])

    def row(self, name, c, ab, general=None):
        tag, *a = name
        if tag.startswith("klself_"):
            assert self.mode == "kl" and tag[7:] in ("match", "mix", "ensemble")
            return self.row((tag[7:], *a), self.kl_cap, ab, general)
        if tag in ("shearer","ushearer"):
            k, forms = space(tuple(a[0])), tuple(a[1])
            top = space(k+forms)
            assert 2 <= len(forms) <= 64 and len(top) == len(k) + len(forms)
            H = self.U if tag == "ushearer" else self.H
            faces = [H(space(k+forms[:j]+forms[j+1:])) for j in range(len(forms))]
            return lin(*[(1,face) for face in faces], (1-len(forms),H(top)), (-1,H(k)))
        if tag == "cluster_sub":
            w,z = (space(tuple(matrix)) for matrix in a)
            h = self.cluster_entropy
            return lin((1,h(w)), (1,h(z)), (-1,h(intersection(w,z))), (-1,h(space(w+z))))
        if tag == "lift_ineq":
            return self.substituted_inequality(a[0], a[1])
        if tag == "channel_loss":
            w, v, k, shift, noise = a
            w, k = space(tuple(w)), space(tuple(k))
            assert all(reduce(r, w) == 0 for r in k) and not reduce(shift, w) and reduce(v, w)
            fine, coarse = (w, v), (k, v ^ shift)
            z, u = decode_f(noise)
            assert not ((supp(w) | v | shift) & (supp(z) | u))
            def noisy(f):
                labels, output = f
                return space(labels + z), output ^ u
            return lin((1, self.h(coarse)), (-1, self.h(fine)),
                       (-1, self.h(noisy(coarse))), (1, self.h(noisy(fine))))
        if tag in ("triangle", "noise_gain", "series_gain"):
            f, g, h = map(decode_f, a)
            copies = []
            offset = 0
            for z in (f, g, h):
                copies.append(shifted(z, offset))
                offset += (supp(z[0]) | z[1]).bit_length()
                if self.mode in ("gen", "two", "tworec"):
                    offset += offset % 2
            f, g, h = copies
            if tag == "triangle":
                return lin((1, self.distance(f, g)), (1, self.distance(g, h)),
                           (-1, self.distance(f, h)))
            def combine(a, b):
                w, v = a
                z, u = b
                if tag == "noise_gain":
                    return space(w + z), v ^ u
                return join(space(w + z), v ^ u), v
            left, right = combine(f, g), combine(g, h)
            total = combine(left, h)
            row = lin((1, self.h(left)), (1, self.h(right)),
                      (-1, self.h(g)), (-1, self.h(total)))
            return row if tag == "noise_gain" else times(-1, row)
        if tag in ("proxycap", "proxycyc", "proxymatch"):
            assert self.mode in ("symrec", "tworec")
            kinds = ("X",) if self.mode == "symrec" else ("X", "Y")
            if tag == "proxycap":
                kind, f, g = a
                assert kind in kinds
                f, g = decode_f(f), decode_f(g)
                n = (supp(f[0]) | f[1]).bit_length()
                n += n % 2 if self.mode == "tworec" else 0
                d = self.distance(f, shifted(g, n))
                j = self.transfer.R(g) if self.mode == "symrec" else self.Jref(kind, g)
                h0 = self.H((1 if kind == "X" else 2,))
                return lin(
                    (1, d),
                    (1, j),
                    (F(1, 2), self.h(g)),
                    (-F(1, 2), h0),
                    (-1, self.proxy(kind, f)),
                )
            if tag == "proxycyc":
                w, v, k, i = a
                w, k = space(tuple(w)), space(tuple(k))
                f = (w, v)
                x, s = self.cyclic(self.H, w, v, k)
                aa, bb = ab[i]
                root = lin((aa, x), (bb, s), (-1, goal))
            else:
                f = decode_f(a[0])
                n = (supp(f[0]) | f[1]).bit_length()
                n += n % 2 if self.mode == "tworec" else 0
                root = lin((c, self.distance(f, shifted(f, n))), (-1, goal))
            return add(
                root, times(F(2, len(kinds)), add(*[self.proxy(k, f) for k in kinds]))
            )
        if tag == "qbound":
            assert self.mode == "tworec"
            kind, native, *args = a
            assert kind in ("X", "Y") and native in (
                "cond",
                "revcond",
                "conv",
                "revconv",
                "klpos",
                "klflag",
                "bridge",
            )
            if native == "klflag":
                assert self.colors[args[2]] == kind
            self.transfer.R = lambda f: self.Jref(kind, f)
            return self.transfer.row((native, *args), F(0), ab)
        if tag == "qcouple":
            assert self.mode == "tworec"
            f, g = map(decode_f, a[:2])
            p, alpha = map(F, a[2:])
            q = 1 - p
            assert 0 <= p <= 1 and max(0, 2 * p - 1) <= alpha <= min(1, 2 * p)

            def selfdist(z):
                n = (supp(z[0]) | z[1]).bit_length()
                return self.distance(z, shifted(z, n + n % 2))

            return lin(
                (self.reference_cap * p * p, selfdist(f)),
                (self.reference_cap * 2 * p * q, self.distance(f, g)),
                (self.reference_cap * q * q, selfdist(g)),
                (alpha, self.Jref("X", f)),
                (1 - alpha, self.Jref("X", g)),
                (2 * p - alpha, self.Jref("Y", f)),
                (1 - 2 * p + alpha, self.Jref("Y", g)),
                (p, self.h(f)),
                (q, self.h(g)),
                (-F(1, 2), self.H((1,))),
                (-F(1, 2), self.H((2,))),
                (-1, goal),
            )
        if tag == "qensemble":
            assert self.mode == "tworec"
            family = [(decode_f(f), F(p), F(alpha)) for f, p, alpha in a[0]]
            assert all(p > 0 and 0 <= alpha <= 2*p for f,p,alpha in family)
            assert sum(p for f,p,alpha in family) == sum(alpha for f,p,alpha in family) == 1
            terms = [(-1, goal), (-F(1,2), self.H((1,))), (-F(1,2), self.H((2,)))]
            for f,p,alpha in family:
                terms.extend([(alpha,self.Jref("X",f)), (2*p-alpha,self.Jref("Y",f)), (p,self.h(f))])
                width = (supp(f[0]) | f[1]).bit_length()
                width += width % 2
                for other,q,_ in family:
                    terms.append((self.reference_cap*p*q, self.distance(f,shifted(other,width))))
            return lin(*terms)
        if tag in ("qpair", "qmatch", "qmix"):
            assert self.mode == "tworec"
            f = decode_f(a[0])
            baseline = times(F(1, 2), add(self.H((1,)), self.H((2,))))
            if tag == "qpair":
                g = decode_f(a[1])
                kind = a[2]
                assert kind in ("X", "Y")
                other = "Y" if kind == "X" else "X"
                return lin(
                    (self.pair_cap, self.distance(f, g)),
                    (1, self.Jref(kind, f)),
                    (1, self.Jref(other, g)),
                    (F(1, 2), self.h(f)),
                    (F(1, 2), self.h(g)),
                    (-1, baseline),
                    (-1, goal),
                )

            def bias(f):
                return add(self.Jref("X", f), self.Jref("Y", f), self.h(f))

            def selfdist(f):
                n = (supp(f[0]) | f[1]).bit_length()
                return self.distance(f, shifted(f, n + n % 2))

            if tag == "qmatch":
                return lin(
                    (self.reference_cap, selfdist(f)),
                    (1, bias(f)),
                    (-1, baseline),
                    (-1, goal),
                )
            g = decode_f(a[1])
            p = F(a[2])
            assert 0 < p < 1
            q = 1 - p
            return lin(
                (self.reference_cap * p * p, selfdist(f)),
                (self.reference_cap * 2 * p * q, self.distance(f, g)),
                (self.reference_cap * q * q, selfdist(g)),
                (p, bias(f)),
                (q, bias(g)),
                (-1, baseline),
                (-1, goal),
            )
        if tag.startswith("tr_"):
            assert self.mode == "symrec"
            native = tag[3:]
            assert native in (
                "cond",
                "revcond",
                "conv",
                "revconv",
                "klflag",
                "klpos",
                "match",
                "mix",
                "ensemble",
                "general",
                "bridge",
            )
            if native == "general":
                assert self.pair_cap is not None
            row = self.transfer.row((native, *a), self.reference_cap, ab, self.pair_cap)
            if native in ("match", "mix", "ensemble", "general"):
                row = diff(row, self.H((1,)))
            return row
        if tag in ("x", "s"):
            assert self.mode == "inner"
            return xx if tag == "x" else ss
        if tag in ("minor", "column_gain"):
            w = space(tuple(a[0]))
            full = supp(w)

            def restrict(mask, shorten):
                if shorten:
                    return intersection(
                        w, tuple(1 << i for i in reversed(tuple(indices(mask))))
                    )
                return space(tuple(r & mask for r in w))

            if tag == "minor":
                cut = a[1]
                assert cut & ~full == 0
                return lin(
                    (1, self.H(w)),
                    (-1, self.H(restrict(cut, True))),
                    (-1, self.H(restrict(full ^ cut, False))),
                )
            direction, mask, j = a[1:]
            bit = 1 << j
            assert direction in ("delete", "contract") and full & bit
            assert mask & ~full == 0 and not mask & bit
            shorten = direction == "contract"
            small, extension, large = (
                restrict(m, shorten) for m in (mask, mask | bit, full ^ bit)
            )
            step = int(shorten)
            assert len(extension) == len(small) + step and len(w) == len(large) + step
            return lin(
                (1, self.H(extension)),
                (-1, self.H(small)),
                (1, self.H(large)),
                (-1, self.H(w)),
            )
        if tag == "klupper":
            assert self.mode == "kl"
            w, v, rep = space(tuple(a[0][0])), a[0][1], a[1]
            assert reduce(v, w) and not reduce(rep ^ v, w)
            return lin((1, self.H((rep,))), (-1, self.h((w, v))), (-1, self.R((w, v))))
        if tag == "direct":
            assert self.mode in ("outer", "inner", "gen")
            f, rep = a
            w, v = space(tuple(f[0])), f[1]
            assert reduce(v, w) and reduce(rep ^ v, w) == 0
            return diff(times(2, self.H((rep,))), self.R((w, v)))
        if tag == "usub_multi":
            assert self.mode == "inner"
            blocks = [space(tuple(block)) for block in a[0]]
            assert 1 <= len(blocks) <= 33
            top = space(tuple(v for block in blocks for v in block))
            assert len(top) == sum(map(len, blocks))
            return diff(add(*(self.U(block) for block in blocks)), self.U(top))
        if tag == "uinfo":
            assert self.mode == "inner"
            w = space(tuple(a[0]))
            blocks = [space(tuple(b)) for b in a[1]]
            assert 1 not in w and blocks
            used = 0
            for b in blocks:
                mask = supp(b) >> 1
                assert mask and not (used & mask) and 1 not in b
                used |= mask
            total = space(tuple(v for b in blocks for v in b))
            assert all(reduce(v, total) == 0 for v in w)

            def information(z):
                projected = space(tuple(v >> 1 for v in z))
                return diff(self.U(z), self.H(projected))

            return diff(add(*(information(b) for b in blocks)), information(w))
        if tag == "uminfo":
            assert self.mode == "inner"
            w = space(tuple(a[0]))
            assert 1 not in w
            projected = space(tuple(v >> 1 for v in w))
            count = supp(projected).bit_count()
            return lin((F(count, 2), ss), (1, self.H(projected)), (-1, self.U(w)))
        if tag in ("sub", "usub"):
            w, z = map(lambda b: space(tuple(b)), a)
            H = self.U if tag == "usub" else self.H
            return lin(
                (1, H(w)), (1, H(z)), (-1, H(intersection(w, z))), (-1, H(space(w + z)))
            )
        if tag == "inc":
            assert self.ref
            w, v = a
            return self.h((space(tuple(w)), v))
        if tag == "pos":
            assert not self.ref
            return self.H(space(tuple(a[0])))
        if tag == "fiberpos":
            f = (space(tuple(a[0][0])), a[0][1])
            matrix = space(tuple(a[1]))
            assert not self.ref
            width = (supp(f[0]) | f[1]).bit_length()
            if self.mode in ("gen", "two", "tworec"):
                width += width % 2
            copies = [shifted(f, width * j) for j in range(supp(matrix).bit_length())]
            labels = space(tuple(t for w, v in copies for t in w))
            top = space(
                labels + tuple(sum(copies[j][1] for j in indices(r)) for r in matrix)
            )
            return lin(
                (1, self.H(top)), (-1, self.H(labels)), (-len(matrix), self.h(f))
            )
        if tag == "drop":
            w = space(tuple(a[0]))
            assert 1 not in w
            return diff(self.U(w), self.H(space(tuple(v >> 1 for v in w))))
        if tag == "reflect":
            w = space(tuple(a[0]))
            blocks = [space(tuple(t)) for t in a[1]]
            assert space(tuple(v for z in blocks for v in z)) == w and sum(
                map(len, blocks)
            ) == len(w)

            def flip(z):
                return space(tuple(v ^ ((v >> 1).bit_count() % 2) for v in z))

            q = flip(w)
            return lin(
                *[(1, self.U(z)) for z in blocks + list(map(flip, blocks))],
                (-1, self.U(intersection(w, q))),
                (-1, self.U(space(w + q))),
            )
        if tag in ("cond", "revcond"):
            w, v, z, shift = a
            w, z = space(tuple(w)), space(tuple(z))
            assert (
                all(reduce(t, w) == 0 for t in z)
                and reduce(shift, w) == 0
                and reduce(v, w)
            )
            f = (w, v)
            g = (z, v ^ shift)
            loss = diff(self.h(g), self.h(f))
            dr = diff(self.R(g), self.R(f))
            if self.kl:
                return times(-1, dr) if tag == "cond" else add(dr, loss)
            return dr if tag == "cond" else diff(times(2, loss), dr)
        if tag in ("ucond", "urevcond"):
            w, v, z, shift = a
            w, z = space(tuple(w)), space(tuple(z))
            assert (
                all(reduce(t, w) == 0 for t in z)
                and reduce(shift, w) == 0
                and reduce(v, w)
            )
            dr = diff(self.RU(z, v ^ shift), self.RU(w, v))
            loss = diff(self.hu(z, v ^ shift), self.hu(w, v))
            return dr if tag == "ucond" else diff(times(2, loss), dr)
        if tag == "anycyc":
            w, v, k, i = a
            w, k = space(tuple(w)), space(tuple(k))
            x, s = self.cyclic(self.U, w, v, k)
            aa, bb = ab[i]
            return lin(
                (aa, x), (bb, s), (1, self.RU(w, v)), (-1, self.hu(w, v)), (-1, goal)
            )
        if tag == "psub":
            w, z = map(lambda b: space(tuple(b)), a)
            return lin(
                (1, self.PH(w)),
                (1, self.PH(z)),
                (-1, self.PH(intersection(w, z))),
                (-1, self.PH(space(w + z))),
            )
        if tag in ("pcond", "prevcond"):
            w, v, z, shift = a
            w, z = space(tuple(w)), space(tuple(z))
            assert (
                all(reduce(t, w) == 0 for t in z)
                and reduce(shift, w) == 0
                and reduce(v, w)
            )
            dr = diff(self.PR(z, v ^ shift), self.PR(w, v))
            loss = diff(self.ph(z, v ^ shift), self.ph(w, v))
            return dr if tag == "pcond" else diff(times(2, loss), dr)
        if tag == "bridge":
            f, g = map(decode_f, a)
            w, v = f
            k, u = g
            common = space(w + k + (u ^ v,))
            assert reduce(u, common)
            same = self.h((common, u))
            if self.kl:
                return lin((1, self.R(g)), (-1, self.R(f)), (1, self.h(g)), (-1, same))
            assert not self.ref
            return lin((1, self.R(g)), (-1, self.R(f)), (2, self.h(f)), (-2, same))
        if tag in ("pconv", "prevconv"):
            f, g = [(space(tuple(w)), v) for w, v in a]
            self.pd(f, g)  # checks independent blocks
            z = (space(f[0] + g[0]), f[1] ^ g[1])
            gain = diff(self.ph(*z), self.ph(*f))
            dr = diff(self.PR(*z), self.PR(*f))
            return dr if tag == "prevconv" else diff(times(2, gain), dr)
        if tag == "pcyc":
            w, v, k, i = a
            w, k = space(tuple(w)), space(tuple(k))
            x, s = self.cyclic(self.PH, w, v, k)
            aa, bb = ab[i]
            return lin((aa, x), (bb, s), (1, self.pcost((w, v))), (-1, goal))
        if tag in ("pmatch", "pmix"):
            f = (space(tuple(a[0][0])), a[0][1])
            n = 2 * pair_mask(supp(f[0]) | f[1]).bit_length()
            df = self.pd(f, shifted(f, n))
            if tag == "pmatch":
                return lin((c, df), (1, self.pcost(f)), (-1, goal))
            g = (space(tuple(a[1][0])), a[1][1])
            p = F(a[2])
            assert 0 < p < 1
            q = 1 - p
            ng = 2 * pair_mask(supp(g[0]) | g[1]).bit_length()
            dg = self.pd(g, shifted(g, ng))
            return lin(
                (p, self.pcost(f)),
                (q, self.pcost(g)),
                (c * p * p, df),
                (c * 2 * p * q, self.pd(f, shifted(g, n))),
                (c * q * q, dg),
                (-1, goal),
            )
        if tag in ("conv", "revconv"):
            f, g = map(decode_f, a)
            assert not ((supp(f[0]) | f[1]) & (supp(g[0]) | g[1]))
            z = (space(f[0] + g[0]), f[1] ^ g[1])
            gain = diff(self.h(z), self.h(f))
            dr = diff(self.R(z), self.R(f))
            if self.kl:
                return times(-1, dr) if tag == "conv" else add(dr, gain)
            return diff(times(2, gain), dr) if tag == "conv" else dr
        if tag == "klplus":
            assert self.kl
            f = decode_f(a[0])
            return add(self.R(f), self.h(f))
        if tag in ("klpos", "klflag"):
            assert self.kl
            f = decode_f(a[0])
            if tag == "klpos":
                return self.R(f)
            larger, idx, shift = a[1:]
            z = space(tuple(larger))
            w, v = f
            assert (
                all(reduce(t, z) == 0 for t in w)
                and reduce(v, z)
                and reduce(shift, z) == 0
            )
            u = v ^ shift
            assert u >> idx & 1
            k = intersection(
                z, space(tuple(1 << j for j in indices(supp(z)) if j != idx))
            )
            return lin((1, self.h((k, u))), (-1, self.h((z, u))), (-1, self.R(f)))
        if tag == "ensemble":
            families = [(decode_f(f), F(p)) for f, p in a[0]]
            assert all(p > 0 for _, p in families) and sum(p for _, p in families) == 1
            terms = [(-1, goal)]
            for f, p in families:
                terms.append((p, self.cost(f)))
                n = (supp(f[0]) | f[1]).bit_length()
                n += n % 2 if self.mode in ("two", "gen", "tworec") else 0
                for g, q in families:
                    terms.append((c * p * q, self.distance(f, shifted(g, n))))
            return lin(*terms)
        if tag in ("match", "mix", "general"):
            f, g = map(decode_f, a[:2])
            if tag == "general":
                assert general is not None
                return lin(
                    (general, self.distance(f, g)),
                    (F(1, 2), self.cost(f)),
                    (F(1, 2), self.cost(g)),
                    (-1, goal),
                )

            def duplicate(z):
                n = (supp(z[0]) | z[1]).bit_length()
                return shifted(
                    z, n + (n % 2 if self.mode in ("two", "gen", "tworec") else 0)
                )

            if tag == "match":
                assert f == g
                return lin(
                    (c, self.distance(f, duplicate(f))), (1, self.cost(f)), (-1, goal)
                )
            p = F(a[2])
            assert 0 < p < 1
            q = 1 - p
            return lin(
                (p, self.cost(f)),
                (q, self.cost(g)),
                (c * p * p, self.distance(f, duplicate(f))),
                (c * 2 * p * q, self.distance(f, g)),
                (c * q * q, self.distance(g, duplicate(g))),
                (-1, goal),
            )
        if tag in ("cyc", "ucyc"):
            w, v, k, i = a
            w, k = space(tuple(w)), space(tuple(k))
            if tag == "ucyc":
                assert 1 in w and 1 not in k
                f = (space(tuple(t >> 1 for t in w)), v >> 1)
                H = self.U
            else:
                f = (w, v)
                H = self.H
            x, s = self.cyclic(H, w, v, k)
            aa, bb = ab[i]
            return lin((aa, x), (bb, s), (1, self.cost(f)), (-1, goal))
        if tag == "rotate":
            assert self.mode == "inner"
            aa, bb = ab[a[0]]
            return lin((1 + bb, xx), ((1 + aa + bb) / 2, ss), (-1, goal))
        raise ValueError(tag)

    def primary(self):
        if self.ref:
            return self.distance(((), 1), ((), 2))
        return self.H((3,))


def elementary_identities():
    m = Diagram("one")
    m.colors = tuple(str(i) for i in range(256))
    f = lambda v: ((), v)
    a, b, c, d = 1, 2, 4, 8
    p, q, r, s = a ^ b, c ^ d, a ^ c, a ^ b ^ c ^ d
    cmi = m.row(("sub", space((p, s)), space((r, s))), F(0), [])
    primary = lin(
        (1, m.distance(f(p), f(q))),
        (1, m.distance(((p,), a), ((q,), c))),
        (1, cmi),
        (-1, m.distance(f(a), f(c))),
        (-1, m.distance(f(b), f(d))),
    )
    assert not primary and 14 * F(1, 16) < 1
    m = Diagram("inner")
    reflection = m.row(("reflect", (4, 2), ((4,), (2,))), F(0), [])
    conditioning = m.row(("drop", (6,)), F(0), [])
    assert add(reflection, conditioning) == lin((1, xx), (1, ss), (-1, m.H((3,))))
    # An odd-width X input must be replicated at the next X position.
    typed = Diagram("gen")
    two_copies = typed.row(("fiberpos", ((), 1), (3,)), F(0), [])
    assert two_copies == typed.H((5,)) and two_copies != typed.H((3,))


def four_copy_test(curve, trial, mode="outer"):
    """All scalar flags on four copies, with both penalty directions and mixtures."""
    m = Diagram(mode)
    spaces = [()]
    seen = {()}
    for w in spaces:
        for v in range(1, 16):
            if reduce(v, w) != v:
                continue
            t = join(w, v)
            if t not in seen:
                seen.add(t)
                spaces.append(t)
    rows = {}

    def put(name):
        row = m.row(name, trial, curve, trial + 1)
        if row:
            rows.setdefault(tuple(sorted(row.items())), (name, row))

    flags = {}
    for t in spaces:
        put(("pos", t))
        planes = list(hyperplanes(t))
        for (u, _), (z, _) in combinations(planes, 2):
            put(("sub", u, z))
        for w, v in planes:
            f = flag(w, v)
            enc = space(tuple(a << 1 for a in f[0]) + ((f[1] << 1) | 1,))
            flags.setdefault(code_key(enc, m.special), f)
            for k, b in hyperplanes(w):
                for i in range(len(curve)):
                    put(("cyc", w, v, k, i))
    fs = list(flags.values())
    for f in fs:
        w, v = f
        if mode == "kl":
            put(("klpos", f))
            put(("klplus", f))
            for z in spaces:
                if not reduce(v, z) or any(reduce(a, z) for a in w):
                    continue
                for shift in vectors(z):
                    for j in indices(v ^ shift):
                        put(("klflag", f, z, j, shift))
        for z in spaces:
            if z == w or any(reduce(a, w) for a in z):
                continue
            for t in vectors(w):
                for tag in ("cond", "revcond"):
                    put((tag, w, v, z, t))
        blocks = parts(w) + [1 << i for i in indices(v & ~supp(w))]
        for mask in range(1, (1 << len(blocks)) - 1):
            b = sum(blocks[i] for i in indices(mask))
            if not (v & b and v & ~b):
                continue
            g = (tuple(a for a in w if a & b), v & b)
            h = (tuple(a for a in w if a & ~b), v & ~b)
            for tag in ("conv", "revconv"):
                put((tag, g, h))
        if (supp(w) | v).bit_count() <= 2:
            put(("match", f, f))
    for i, f in enumerate(fs):
        nf = (supp(f[0]) | f[1]).bit_count()
        for g in fs[: i + 1]:
            ng = (supp(g[0]) | g[1]).bit_count()
            if nf + ng > 4:
                continue
            gz = shifted(g, (supp(f[0]) | f[1]).bit_length())
            put(("general", f, gz))
            if max(nf, ng) <= 2 and f != g:
                for p in ("1/5", "1/4", "1/2", "3/4", "4/5"):
                    put(("mix", f, gz, p))
    return m, list(rows.values())


def verify_identity(entry, model, diagonal, curve, general, expected):
    """Check a weighted identity using integer sums for each coefficient denominator."""
    from math import lcm

    if "weight_denominator" in entry:
        encoded = [
            entry["weight_denominator"],
            *(value for _, value in entry["weights"]),
        ]
        assert all(
            isinstance(value, str) and value.isascii() and value.isdecimal()
            for value in encoded
        )
        denominator = int(encoded[0])
        multipliers = [int(value) for value in encoded[1:]]
    else:
        rational = [F(value) for _, value in entry["weights"]]
        denominator = lcm(*(w.denominator for w in rational))
        multipliers = [w.numerator * (denominator // w.denominator) for w in rational]
    assert denominator > 0 and multipliers and all(w > 0 for w in multipliers)
    totals = {}
    for (name, _), multiplier in zip(entry["weights"], multipliers):
        for key, coefficient in model.row(name, diagonal, curve, general).items():
            denominators = totals.setdefault(key, Counter())
            denominators[coefficient.denominator] += multiplier * coefficient.numerator
    for key in totals.keys() | expected.keys():
        accumulated = sum(F(n, d) for d, n in totals.get(key, {}).items() if n)
        assert accumulated == denominator * expected.get(key, 0), (entry["id"], key)


def verify(path=ROOT / "r5_weights.json"):
    if not __debug__:
        raise RuntimeError("Run without -O so every assertion executes.")
    data = json.loads(Path(path).read_text())
    c = F(data["c"])
    ab = [tuple(map(F, p)) for p in data["curve"]]
    kab = [tuple(map(F, pair)) for pair in data.get("kl_curve", [])]
    kb = F(data.get("kl_trial", 1))
    assert kb > 0 and all(min(pair) > 0 for pair in kab)
    assert c > 0 and all(min(p) > 0 for p in ab)
    elementary_identities()
    results = {}
    bootstrap_ids = {"outer"} | {"branch" + str(i) for i in range(len(ab))}
    general_trial = F(data["general_trial"]) if "general_trial" in data else None
    if general_trial is not None:
        assert general_trial > 0
        bootstrap_ids.add("genboot")
    for entry in data["identities"]:
        tag = entry["id"]
        mode = entry["mode"]
        special = tag.startswith("klbranch")
        if tag == "kluniform":
            assert entry is data["identities"][-1]
        else:
            assert all(name[0] != "klplus" for name, _ in entry["weights"])
        row_curve = kab if special else ab
        if special:
            assert mode == "inner" and kab and 0 <= entry["target"] < len(kab)
        if tag in bootstrap_ids:
            assert not (results.keys() - bootstrap_ids)
        else:
            assert bootstrap_ids <= results.keys() and 0 < results["outer"] < c
        if tag in ("outer", "refine"):
            assert mode == "outer"
        elif tag == "genboot":
            assert mode == "gen" and general_trial and F(entry["bound"]) < general_trial
        elif mode == "inner":
            assert isinstance(entry["target"], int) and 0 <= entry["target"] < len(
                row_curve
            )
        else:
            assert (
                (tag == mode and mode in ("gen", "one", "two", "kl"))
                or (mode == "gen" and tag.startswith("genstep") and "gen" in results)
                or (mode == "symrec" and tag.startswith("symstep"))
                or (mode == "tworec" and tag.startswith("twostep"))
                or (mode == "kl" and (tag.startswith("klstep") or tag == "kluniform"))
            )

        m = Diagram(mode)
        bound = F(entry["bound"])
        assert bound > 0
        if mode == "kl":
            assert tag == "kluniform" or all(
                name[0] != "klplus" for name, _ in entry["weights"]
            )
            if tag.startswith("klstep") or tag == "kluniform":
                m.kl_cap = F(entry["kl_cap"])
                assert 0 < bound < m.kl_cap
                assert m.kl_cap >= min(
                    v
                    for k, v in results.items()
                    if k in ("outer", "kl") or k.startswith("klstep")
                )
        if entry.get("use_klcurve"):
            assert (
                mode == "kl"
                and (tag.startswith("klstep") or tag == "kluniform")
                and kab
            )
            assert all("klbranch" + str(j) in results for j in range(len(kab)))
            scale = max(F(1), m.kl_cap / kb)
            row_curve = ab + [(scale * a, scale * b) for a, b in kab]
        if mode in ("symrec", "tworec"):
            m.reference_cap = F(entry["reference_cap"])
            prior = [
                v for k, v in results.items() if k == "one" or k.startswith("symstep")
            ]
            assert prior and m.reference_cap >= min(prior)
            if mode == "tworec" or "pair_cap" in entry:
                m.pair_cap = F(entry["pair_cap"])
                assert m.pair_cap >= min(
                    v
                    for k, v in results.items()
                    if k == "two" or k.startswith("twostep")
                )

        if mode == "inner":
            index = entry["target"]
            norm = lin((row_curve[index][0], xx), (row_curve[index][1], ss))
        else:
            norm = m.primary()
        if tag in ("outer", "genboot") or mode == "inner":
            license_c = kb if special else c
        elif tag == "refine":
            license_c = F(entry["trial"])
            assert 0 < bound < license_c <= results["outer"]
        else:
            known = results.get("refine", results["outer"])
            license_c = F(entry.get("diagonal", known))
            assert license_c >= known
        known_general = min(
            [license_c + 1]
            + [v for k, v in results.items() if k in ("gen", "genboot") or k.startswith("genstep")]
        )
        if general_trial is not None and tag in bootstrap_ids:
            known_general = general_trial
        general = F(entry.get("general", known_general))
        assert general >= known_general
        if tag == "refine":
            assert all(name[0] != "general" for name, _ in entry["weights"])

        expected = lin((bound, norm), (-1, goal))
        verify_identity(entry, m, license_c, row_curve, general, expected)
        assert tag not in results
        results[tag] = bound
        if mode == "inner":
            assert (
                tag == ("klbranch" if special else "branch") + str(index) and bound < 1
            )
        print(
            f"{tag:12} {float(bound):.12f}  ({len(entry['weights'])} exact multipliers)"
        )
    assert all("branch" + str(i) in results for i in range(len(ab)))
    assert all("klbranch" + str(i) in results for i in range(len(kab)))
    assert {"outer", "one", "two", "kl"} <= results.keys() and 0 < results["outer"] < c
    for test in data.get("four_copy_rays", []):
        trial = F(test["trial"])
        m, rows = four_copy_test(ab, trial, test["mode"])
        vals = {int(k): F(v) for k, v in test["values"].items()}

        def ev(r):
            return sum(F(z) * vals[k] for k, z in r.items())

        assert len(rows) == test["rows"] and ev(m.primary()) == 1 and vals[-1] == trial
        assert all(ev(row) >= 0 for _, row in rows)
        print(
            f"{test['mode']}: four-copy obstruction at {trial} verified on {len(rows)} distinct inequalities."
        )
    if "reported" in data:
        bounds = {k: F(v) for k, v in data["reported"].items()}
        actual = conclusions(results)
        assert set(bounds) == set(actual) and all(
            0 < actual[k] < bounds[k] for k in actual
        )
    common_ratio = max(
        [results["outer"] / c] + [results["branch" + str(i)] for i in range(len(ab))]
    )
    if general_trial is not None:
        common_ratio = max(common_ratio, results["genboot"] / general_trial)
    assert common_ratio < 1
    print(
        f"Elementary start 16; {len(ab)} common points and outer, maximum ratio {float(common_ratio):.12f}."
    )
    if kab:
        kl_ratio = max(results["klbranch" + str(i)] for i in range(len(kab)))
        assert kl_ratio < 1
        print(f"{len(kab)} KL cyclic points, maximum ratio {float(kl_ratio):.12f}.")
    final = conclusions(results)
    universal = min(v for k,v in results.items() if k in ("outer", "refine", "kl") or k.startswith("klstep"))
    assert universal < 4 and final["cover"] < 5
    assert final["two"] < F(21,4) and final["one"] < F(5,2)
    print(f"Universal KL {float(universal):.12f}; covering below five: {final['cover'] < 5}.")
    count = sum(len(e["weights"]) for e in data["identities"])
    print(
        f"{len(results)} identities and {count} positive rational multipliers verified."
    )
    return results


def conclusions(results):
    return {
        "cover": 1
        + min(
            v
            for k, v in results.items()
            if k in ("outer", "refine", "kl", "kluniform") or k.startswith("klstep")
        ),
        "two": min(
            v for k, v in results.items() if k == "two" or k.startswith("twostep")
        ),
        "one": min(
            v for k, v in results.items() if k == "one" or k.startswith("symstep")
        )
        / 2,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=ROOT / "r5_weights.json")
    parser.add_argument(
        "--fractions",
        action="store_true",
        help="Print the four unrounded exact quotients",
    )
    args = parser.parse_args()
    results = verify(args.data)
    values = conclusions(results)
    if args.fractions:
        universal = min(v for k,v in results.items() if k in ("outer","refine","kl") or k.startswith("klstep"))
        print(f"universal KL = {universal}")
        for name, value in values.items():
            print(f"{name} = {value}")
    print(
        "Covering %.12f, two-law %.12f, one-law %.12f"
        % (values["cover"], values["two"], values["one"])
    )
