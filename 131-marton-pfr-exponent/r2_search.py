"""Sparse binary-copy LP discovery. Highs is used only here."""

import argparse
import os
import json
from itertools import combinations
from functools import lru_cache
import numpy as np
from scipy.sparse import coo_matrix
import highspy
from r1_cert import recover_dual
from pathlib import Path
from r2_cert import (
    Diagram,
    F,
    code_key,
    decode_f,
    diff,
    flag,
    goal,
    hyperplanes,
    indices,
    join,
    lin,
    pair_key,
    pair_mask,
    parts,
    reduce,
    remap,
    shifted,
    space,
    ss,
    supp,
    times,
    vectors,
    xx,
)


def freeze(x):
    return tuple(map(freeze, x)) if isinstance(x, (tuple, list)) else x


@lru_cache(maxsize=32)
def spaces(n, colors):
    current = [()]
    seen = set()
    for w in current:
        for i in range(1, 1 << n):
            if reduce(i, w) != i:
                continue
            t = join(w, i)
            k = code_key(t, colors)
            if k not in seen:
                seen.add(k)
                current.append(t)
    return current


class Search:
    @classmethod
    def empty(cls, mode):
        result = cls.__new__(cls)
        result.initialize(mode)
        return result

    def initialize(self, mode):
        self.m = Diagram(mode)
        if self.m.kl and os.environ.get("R2_TILT"):
            self.m.tilt = F(os.environ["R2_TILT"])
        self.mode = mode
        self.base = []
        self.brs = []
        self.invs = []
        self.seen = set()
        self.tops = {}
        self.shapes = {}
        self.ab = [(F(0), F(0)), (F(1), F(0)), (F(0), F(1))]

    def __init__(self, mode, cap=4, large=8, depth=5):
        self.initialize(mode)
        m = self.m
        n = depth
        for w in spaces(n, m.colors[:n]):
            self.shannon(w, False)
            if not m.ref:
                self.push(("pos", w))
        if mode == "inner":
            self.push(("x",))
            self.push(("s",))
            for w in spaces(n + 1, m.special[: n + 1]):
                self.shannon(w, True)
                if 1 not in w:
                    self.push(("drop", w))

        def addflag(w, v):
            w, v = flag(w, v)
            enc = space(tuple(a << 1 for a in w) + ((v << 1) | 1,))
            key = code_key(enc, m.special)
            if key not in self.shapes:
                self.shapes[key] = (w, v)

        for t in range(1, cap + 1):
            patterns = [tuple(range(t))]
            if mode in ("two", "gen"):
                patterns = [
                    tuple(range(0, 2 * j, 2)) + tuple(range(1, 2 * (t - j), 2))
                    for j in range(t + 1)
                ]
            for ii in patterns:

                def lift(v):
                    return sum(1 << ii[j] for j in indices(v))

                for w0 in spaces(t, tuple(m.colors[i] for i in ii)):
                    for v in range(1, 1 << t):
                        if reduce(v, w0) == v:
                            addflag(tuple(lift(a) for a in w0), lift(v))
        # Parallel sums and parity-check (repetition) blocks, at several scales.
        for n in range(2, large + 1):
            full = (1 << n) - 1
            parity = space(tuple(1 ^ (1 << i) for i in range(1, n)))
            if m.mode not in ("two", "gen") or n <= 8:
                addflag((), full)
                addflag(parity, 1)
            if mode == "inner":
                lines = [(1 << (i + 1),) for i in range(n)]
                self.push(
                    ("reflect", tuple(reversed([p[0] for p in lines])), tuple(lines))
                )
                ev = space(tuple(t << 1 for t in parity))
                self.push(("drop", ev))
            if n > 4 and n % 2 == 0:
                k = n // 2
                pairs_ = tuple(3 << (2 * i) for i in range(k))
                addflag(space(pairs_), sum(1 << (2 * i) for i in range(k)))
                addflag(space(tuple(pairs_[0] ^ a for a in pairs_[1:])), pairs_[0])
                # The two binary polar transforms in a rectangular array.
                even = space(tuple(1 ^ (1 << i) for i in range(1, k)))
                addflag(space(even + tuple(a << k for a in even)), 1 ^ (1 << k))
                addflag(((1 << n) - 1,), (1 << k) - 1)
        fs = list(self.shapes.values())
        for f in fs:
            w, v = f
            kmax = (supp(w) | v).bit_length()
            if not m.ref:
                ws = (
                    list(hyperplanes(w))
                    if len(w) <= 4
                    else [(space(w[:j] + w[j + 1 :]), w[j]) for j in range(len(w))]
                )
                subs = [()] + [z for z, b in ws]
                for z in set(subs):
                    shifts = vectors(w) if len(w) <= 4 else [0, *w]
                    for s in shifts:
                        if not w:
                            continue
                        for kind in ("cond", "revcond"):
                            self.push((kind, w, v, z, s))
                blocks = parts(w) + [1 << i for i in indices(v & ~supp(w))]
                for block in blocks:
                    other = (supp(w) | v) ^ block
                    if not v & block or not v & other:
                        continue
                    f1 = (tuple(a for a in w if a & block), v & block)
                    f2 = (tuple(a for a in w if a & other), v & other)
                    for kind in ("conv", "revconv"):
                        self.push((kind, f1, f2))
                if m.kl:
                    self.push(("klpos", f))
                    larger = [w]
                    if kmax <= 4:
                        r = kmax + 1
                        more = {w}
                        todo = [w]
                        for z in todo:
                            for t in range(1, 1 << r):
                                if reduce(t, z) != t:
                                    continue
                                a = join(z, t)
                                if reduce(v, a) and a not in more:
                                    more.add(a)
                                    todo.append(a)
                        larger = todo
                    for z in larger:
                        for s in vectors(z) if len(z) <= 4 else [0, *z]:
                            for j in indices(v ^ s):
                                self.push(("klflag", f, z, j, s))
            self.inverse(("match", f, f))
            for z, b in self.hyp(w):
                self.branch(("cyc", w, v, z))
            if mode == "inner":
                w2 = join(tuple(a << 1 for a in w), 1)
                for z, b in self.hyp(w2):
                    if 1 not in z:
                        self.branch(("ucyc", w2, v << 1, z))
        if mode == "inner":
            # All selections of posterior in an unconditional cyclic quotient.
            # Couple their penalties to the conditional ensemble along flag chains.
            un = 1 + min(cap, 4)
            for top in spaces(un, m.special[:un]):
                if not top:
                    continue
                for w, v in hyperplanes(top):
                    choices = [(), *list(k for k, b in hyperplanes(w))]
                    for k in set(choices):
                        for t in vectors(w):
                            if w == k:
                                continue
                            self.push(("ucond", w, v, k, t))
                            self.push(("urevcond", w, v, k, t))
                    if 1 not in top:
                        wc = join(w, 1)
                        self.push(("ucond", wc, v, w, 0))
                        self.push(("urevcond", wc, v, w, 0))
                    for k, b in hyperplanes(w):
                        self.branch(("anycyc", w, v, k))
        if mode == "inner":
            self.paired_diagram()

        if mode == "inner":
            self.branch(("rotate",))
        for i, f in enumerate(fs):
            w, v = f
            nf = (supp(w) | v).bit_count()
            for g in fs[: i + 1]:
                ng = (supp(g[0]) | g[1]).bit_count()
                if max(nf, ng) > max(4, large // 2) or nf + ng > max(6, large):
                    continue
                k = (supp(w) | v).bit_length()
                g2 = shifted(g, k + (k % 2 if mode in ("two", "gen") else 0))
                if m.ref or m.kl or mode == "gen" or os.environ.get("R2_GENERAL"):
                    self.inverse(("general", f, g2))
                if g != f and (nf + ng <= 6 or max(nf, ng) <= large // 2):
                    for p in ("1/5", "1/2", "4/5"):
                        self.inverse(("mix", f, g2, p))
        if os.environ.get("R2_LIFT"):
            self.lifts(large)
        if os.environ.get("R2_RECT"):
            self.rectangles(int(os.environ["R2_RECT"]))
        if os.environ.get("R2_POLAR"):
            self.polar(int(os.environ["R2_POLAR"]))
        if os.environ.get("R2_FLAGS"):
            self.flag_minors(os.environ["R2_FLAGS"])
        if os.environ.get("R2_UNEQUAL"):
            self.unequal(int(os.environ["R2_UNEQUAL"]))
        if os.environ.get("R2_BRIDGE") and not m.ref:
            self.bridges(os.environ["R2_BRIDGE"])
        if os.environ.get("R2_INDEP"):
            self.independent_bridges()
        # Complete local Shannon diamonds for the actual larger support spaces.
        for (_, unc), w in list(self.tops.items()):
            self.shannon(w, unc, limit=3)
            if not unc and not m.ref:
                self.push(("pos", w))
            if unc and 1 not in w:
                self.push(("drop", w))
        if mode == "inner":
            for (_, unc), w in list(self.tops.items()):
                if not unc or not w or 1 in w or len(w) > 8:
                    continue
                self.push(("reflect", w, tuple((v,) for v in w)))
                # Decompose in the other natural basis as well.
                if len(w) >= 2:
                    v = w[-1]
                    blocks = tuple((a ^ v,) for a in w[:-1]) + ((v,),)
                    self.push(("reflect", w, blocks))
        if os.environ.get("R2_MINORS"):
            for (_, unc), w in list(self.tops.items()):
                if len(w) > 12:
                    continue
                tag = "usub" if unc else "sub"
                keep = list(indices(supp(w)))
                axes = [1 << j for j in keep]
                for i, j in combinations(axes, 2):
                    self.push((tag, join(w, i), join(w, j)))
                planes = (
                    self.hyp(w)
                    if len(w) <= 4
                    else [(space(w[:j] + w[j + 1 :]), w[j]) for j in range(len(w))]
                )
                for k, v in planes:
                    for e in axes:
                        self.push((tag, w, join(k, e)))
                if (
                    not unc
                    and mode == "inner"
                    and all(v.bit_count() % 2 == 0 for v in w)
                ):
                    for e in axes:
                        t = join(w, e)
                        raw = space(tuple(v << 1 for v in t))
                        for parts_ in [
                            tuple((v,) for v in raw),
                            tuple(tuple(v for v in raw if v & b) for b in parts(raw)),
                        ]:
                            self.push(("reflect", raw, parts_))
                        if len(t) <= 5:
                            for mask in range(1, 1 << len(t)):
                                raw = space(
                                    tuple(
                                        (v << 1) ^ ((mask >> j) & 1)
                                        for j, v in enumerate(t)
                                    )
                                )
                                self.push(("reflect", raw, tuple((v,) for v in raw)))
                if not unc:
                    for i in axes:
                        z = join(w, i)
                        self.push(("sub", w, (i,)))
                        self.push(("sub", z, space(tuple(axes))))
        print(
            mode,
            len(self.base),
            "elementary",
            len(self.brs),
            "cyclic geometries",
            len(self.invs),
            "inverse geometries",
            len(m.symbols),
            "coordinates",
            flush=True,
        )

    def bridges(self, prefix):
        mode = "inner" if self.mode == "inner" else "outer"
        inputs = list(self.shapes.values())
        for n in stored_names(prefix, mode):
            tag = n[0]
            if tag in ("match", "mix", "conv", "revconv", "bridge"):
                inputs.extend(n[1:3])
            if tag in ("cond", "revcond", "cyc"):
                inputs.append((n[1], n[2]))
        fs = {}
        for w, v in inputs:
            w, v = flag(w, v)
            ii = tuple(indices(supp(w) | v))
            if self.mode not in ("gen", "two"):
                w = space(tuple(remap(t, ii) for t in w))
                v = remap(v, ii)
            key = code_key(
                space(tuple(t << 1 for t in w) + ((v << 1 | 1),)), self.m.special
            )
            fs.setdefault(key, (w, v))
        for f in fs.values():
            w, v = f
            n = (supp(w) | v).bit_length()
            if n > 64:
                continue
            ii = list(range(n))[:8] + list(range(max(1, n - 3), n))
            ii = list(dict.fromkeys(ii))
            cand = [((), 1 << i) for i in ii]
            cand.extend(((), a) for a in [v, *w] if a)
            for i, j in combinations(ii, 2):
                vec = (1 << i) ^ (1 << j)
                cand.extend([((), vec), ((vec,), 1 << i)])
            for j in (3, 4, 5, 6, 8):
                if j <= n:
                    for offs in {0, (n - j) // 2, n - j}:
                        v0 = ((1 << j) - 1) << offs
                        k0 = space(
                            tuple(
                                (1 << offs) ^ (1 << i)
                                for i in range(offs + 1, offs + j)
                            )
                        )
                        cand.extend([((), v0), (k0, 1 << offs)])
            for g in set(cand):
                k, u = g
                joint = space(w + k + (u ^ v,))
                if not reduce(u, joint):
                    continue
                self.push(("bridge", f, g))
                self.push(("bridge", g, f))

    def independent_bridges(self):
        if self.m.ref:
            return
        known = list(self.shapes.values())
        for n, b, d in list(self.invs):
            if n[0] in ("mix", "general"):
                f, g = n[1:3]
                self.push(("bridge", f, g))
                self.push(("bridge", g, f))
        # Price the same comparison against short, independently drawn proxies.
        for n, b, x, y in list(self.brs):
            if n[0] != "cyc":
                continue
            f = flag(n[1], n[2])
            width = (supp(f[0]) | f[1]).bit_length()
            if width > 62:
                continue
            for z in known:
                if (supp(z[0]) | z[1]).bit_count() > 3:
                    continue
                g = shifted(z, width + (width % 2 if self.mode == "gen" else 0))
                self.push(("bridge", f, g))
                self.push(("bridge", g, f))

    def unequal(self, maxwidth):
        original = self.tops.copy()

        def atom(k, kind):
            return (
                ((), (1 << k) - 1)
                if kind == 0 or k == 1
                else (space(tuple(1 ^ (1 << j) for j in range(1, k))), 1)
            )

        patterns = set()
        for k in (1, 2, 3, 4, 5, 6, 8, 10, 12):
            for l in (1, 2, 3, 4, 5, 6, 8):
                if l > k:
                    continue
                for m in {1, l, k, max(1, k - l)}:
                    for signs in [
                        (0, 0, 0),
                        (1, 1, 1),
                        (0, 1, 1),
                        (1, 0, 0),
                        (1, 0, 1),
                        (0, 1, 0),
                    ]:
                        if k + l + m <= maxwidth:
                            patterns.add(tuple(sorted(zip((k, l, m), signs))))
        for pat in sorted(patterns):
            fs = []
            off = 0
            for k, sign in pat:
                fs.append(shifted(atom(k, sign), off))
                off += k
            labels = space(tuple(a for w, v in fs for a in w))

            def lv(v):
                return sum(fs[j][1] for j in indices(v))

            def lift(w):
                return space(labels + tuple(lv(v) for v in w))

            for w, v, cond in [
                ((3,), 5, ()),
                ((5,), 3, ()),
                ((6,), 3, ()),
                ((7, 1), 2, (7,)),
                ((7, 2), 1, (7,)),
                ((7, 4), 1, (7,)),
                ((3,), 4, ()),
                ((5,), 2, ()),
                ((6,), 1, ()),
            ]:
                W = lift(w)
                V = lv(v)
                K = lift(cond)
                f = flag(W, V)
                self.branch(("cyc", W, V, K))
                self.inverse(("match", f, f))
                if not self.m.ref:
                    for t in (0, next(s for s in W if reduce(s, K))):
                        for tag in ("cond", "revcond"):
                            self.push((tag, W, V, K, t))
                    blocks = parts(f[0]) + [1 << i for i in indices(f[1] & ~supp(f[0]))]
                    for b in blocks:
                        if not f[1] & b or not f[1] & ~b:
                            continue
                        g = (tuple(a for a in f[0] if a & b), f[1] & b)
                        h = (tuple(a for a in f[0] if a & ~b), f[1] & ~b)
                        for tag in ("conv", "revconv"):
                            self.push((tag, g, h))
                            self.push((tag, h, g))
                b = next(s for s in W if reduce(s, K))
                self.push(("sub", join(K, V), join(K, V ^ b)))
            for f, g in combinations(fs, 2):
                wf = space(f[0] + g[0])
                for name in ("conv", "revconv") if not self.m.ref else ():
                    self.push((name, f, g))
                    self.push((name, g, f))
                for p in ("1/5", "1/2", "4/5"):
                    self.inverse(("mix", f, g, p))
                W = join(wf, f[1] ^ g[1])
                for v in (f[1], g[1]):
                    if not self.m.ref:
                        for tag in ("cond", "revcond"):
                            self.push((tag, W, v, wf, 0))
                    self.inverse(("match", flag(W, v), flag(W, v)))
        self.tops = original

    def flag_minors(self, prefix):
        mode = "inner" if self.mode == "inner" else "outer"
        inputs = []
        original = self.tops.copy()
        for n in stored_names(prefix, mode):
            tag = n[0]
            if tag in ("match", "mix", "conv", "revconv"):
                inputs.extend(n[1:3])
            if tag in ("cond", "revcond", "cyc"):
                inputs.append((n[1], n[2]))
        flags = {}

        def register(g):
            w, v = flag(*g)
            ii = tuple(indices(supp(w) | v))
            if self.mode not in ("two", "gen"):
                w = space(tuple(remap(t, ii) for t in w))
                v = remap(v, ii)
            key = code_key(
                space(tuple(t << 1 for t in w) + ((v << 1 | 1),)), self.m.special
            )
            flags.setdefault(key, (w, v))

        for g in inputs:
            register(g)
        for f in list(flags.values()):
            w, v = f
            n = (supp(w) | v).bit_length()
            if n > 56:
                continue
            axes = [1 << i for i in range(n)]
            cuts = axes[:9] + axes[-3:]
            cuts += list(dict.fromkeys(a ^ b for a in axes[:4] for b in axes if a != b))
            cuts += [(1 << (i + 1)) - 1 for i in range(n)]
            signatures = set()
            for cut in cuts:
                flags_ = [(t & cut).bit_count() % 2 for t in w]
                if not any(flags_):
                    continue
                idx = flags_.index(1)
                b = w[idx]
                k = space(
                    tuple(
                        t ^ (b if flag_ else 0)
                        for j, (t, flag_) in enumerate(zip(w, flags_))
                        if j != idx
                    )
                )
                g = flag(k, v)
                h = flag(k, v ^ b)

                def fk(g):
                    z, u = g
                    return code_key(
                        space(tuple(a << 1 for a in z) + ((u << 1 | 1),)),
                        self.m.special,
                    )

                key = (fk(g), fk(h), code_key(k, self.m.colors))
                if key in signatures:
                    continue
                signatures.add(key)
                if not self.m.ref:
                    for shift in (0, b):
                        for tag in ("cond", "revcond"):
                            self.push((tag, w, v, k, shift))
                self.branch(("cyc", w, v, k))
                for z in (g, h):
                    self.inverse(("match", z, z))
                    if not self.m.ref:
                        for axis in (cut,) if cut.bit_count() == 1 else ():
                            K = join(z[0], axis)
                            if reduce(z[1], K):
                                for tag in ("cond", "revcond"):
                                    self.push((tag, K, z[1], z[0], 0))
                self.push(("sub", join(k, v), join(k, v ^ b)))
            for axis in axes:
                if axis in w:
                    continue
                W = join(w, axis)
                if not reduce(v, W):
                    continue
                if not self.m.ref:
                    for tag in ("cond", "revcond"):
                        self.push((tag, W, v, w, 0))
                self.branch(("cyc", W, v, w))
                # Knowing one input removes that coordinate from each other output.
                self.inverse(("match", flag(W, v), flag(W, v)))
        self.tops = original

    def polar(self, maximum):
        # Recursively summarize blocks by sums and by posteriors given contrasts.
        # Each local square has all its Shannon diamonds and cyclic selections.
        original = self.tops.copy()
        todo = [((), 1)]
        known = set()
        for f in todo:
            width = (supp(f[0]) | f[1]).bit_length()
            for n in (2, 3, 4, 5, 6):
                if width * n > maximum or width > 12:
                    continue
                replicas = [shifted(f, j * width) for j in range(n)]
                labels = space(tuple(a for w, v in replicas for a in w))

                def lv(v):
                    return sum(replicas[j][1] for j in indices(v))

                def lift(w):
                    return space(labels + tuple(lv(v) for v in w))

                even = space(tuple(1 ^ (1 << j) for j in range(1, n)))
                full = (1 << n) - 1
                plus = flag(labels, lv(full))
                minus = flag(lift(even), lv(1))
                for g in (plus, minus):
                    enc = space(tuple(z << 1 for z in g[0]) + ((g[1] << 1 | 1),))
                    key = code_key(enc, self.m.special)
                    if key not in known:
                        known.add(key)
                        if (supp(g[0]) | g[1]).bit_length() <= maximum // 2:
                            todo.append(g)
                    self.inverse(("match", g, g))
                for j in range(1, n):
                    left = (
                        space(tuple(a for w, v in replicas[:j] for a in w)),
                        lv((1 << j) - 1),
                    )
                    right = (
                        space(tuple(a for w, v in replicas[j:] for a in w)),
                        lv(full ^ ((1 << j) - 1)),
                    )
                    if not self.m.ref:
                        for tag in ("conv", "revconv"):
                            self.push((tag, left, right))
                            self.push((tag, right, left))
                        for tag in ("cond", "revcond"):
                            self.push(
                                (tag, lift(even), lv(1), lift(space(even[1:])), 0)
                            )
                # All quotient orientations in the elementary <=4-copy kernel.
                if n > 4:
                    continue
                for t in spaces(n, ("B",) * n):
                    if not self.m.ref:
                        self.push(("fiberpos", f, t))
                    pls = list(hyperplanes(t))
                    for (w, _), (u, _) in combinations(pls, 2):
                        self.push(("sub", lift(w), lift(u)))
                    for w, v in pls:
                        W = lift(w)
                        out = lv(v)
                        gf = flag(W, out)
                        if n <= 3:
                            self.inverse(("match", gf, gf))
                        for z, b in hyperplanes(w):
                            self.branch(("cyc", W, out, lift(z)))
                            if not self.m.ref:
                                for tag in ("cond", "revcond"):
                                    self.push((tag, W, out, lift(z), 0))
                                    self.push((tag, W, out, lift(z), lv(b)))
                        if self.mode == "inner" and not w:
                            wc = join(tuple(a << 1 for a in W), 1)
                            self.branch(
                                ("ucyc", wc, out << 1, space(tuple(a << 1 for a in W)))
                            )
        self.tops = original

    def rectangles(self, maximum):
        # A k by n array. Polarize each row by a sum or by conditioning on
        # differences. Quotient the n outputs using two- and three-block partitions.
        def even(ii):
            return space(tuple((1 << ii[0]) ^ (1 << j) for j in ii[1:])) if ii else ()

        smalltops = self.tops.copy()
        for k in (1, 2, 3, 4, 5, 6, 8):
            if self.mode in ("two", "gen") and k % 2:
                continue
            for n in range(2, min(8, maximum // k) + 1):
                row_masks = [((1 << k) - 1) << (k * i) for i in range(n)]
                col_masks = [sum(1 << (k * i + j) for i in range(n)) for j in range(k)]
                row_spaces = [
                    space(tuple(row_masks)),
                    space(
                        tuple(
                            t
                            for i in range(n)
                            for t in even(list(range(k * i, k * i + k)))
                        )
                    ),
                ]
                col_spaces = [
                    space(tuple(col_masks)),
                    space(
                        tuple(
                            t for j in range(k) for t in even(list(range(j, n * k, k)))
                        )
                    ),
                ]
                for r in row_spaces:
                    for z in col_spaces:
                        self.push(("sub", r, z))
                for base in [((), (1 << k) - 1), (even(list(range(k))), 1)]:
                    labels = space(
                        tuple(a << (k * j) for j in range(n) for a in base[0])
                    )

                    def liftv(v):
                        return sum(base[1] << (k * i) for i in indices(v))

                    def lift(w):
                        return space(labels + tuple(liftv(t) for t in w))

                    full = (1 << n) - 1
                    macro = [((), full), (even(list(range(n))), 1)]
                    for a in range(1, n):
                        qa = (1 << a) - 1
                        macro.append(((full,), qa))
                        macro.append(
                            (
                                space(even(list(range(a))) + even(list(range(a, n)))),
                                1 ^ (1 << a),
                            )
                        )

                    def planes(w):
                        # Every mask size, plus cuts along each natural grid block.
                        masks = {1 << i for i in range(len(w))}
                        for t in range(1, len(w) + 1):
                            masks.add((1 << t) - 1)
                            masks.add(((1 << t) - 1) << (len(w) - t))
                        for mask in sorted(masks):
                            i = next(indices(mask))
                            yield (
                                space(
                                    tuple(
                                        v ^ (w[i] if mask >> j & 1 else 0)
                                        for j, v in enumerate(w)
                                        if j != i
                                    )
                                ),
                                w[i],
                            )

                    for w, v in macro:
                        W = lift(w)
                        v2 = liftv(v)
                        T = join(W, v2)
                        f = flag(W, v2)
                        self.inverse(("match", f, f))
                        if not self.m.ref:
                            self.push(("fiberpos", base, join(w, v)))
                        choices = list(planes(w))
                        for k0, b in choices:
                            self.branch(("cyc", W, v2, lift(k0)))
                            if not self.m.ref:
                                for t in (0, b):
                                    for tag in ("cond", "revcond"):
                                        self.push((tag, W, v2, lift(k0), liftv(t)))
                        if self.mode == "inner":
                            raw = space(tuple(a << 1 for a in T))
                            decomps = tuple(
                                tuple(a for a in raw if a & b) for b in parts(raw)
                            )
                            self.push(("reflect", raw, decomps))
                            if all(a.bit_count() % 2 == 0 for a in T):
                                for j in (0, k - 1, k * n - 1):
                                    P = join(raw, 1 << (j + 1))
                                    self.push(
                                        (
                                            "reflect",
                                            P,
                                            tuple(
                                                tuple(a for a in P if a & b)
                                                for b in parts(P)
                                            ),
                                        )
                                    )
                            wc = join(tuple(a << 1 for a in W), 1)
                            for zz, b in [(space(tuple(a << 1 for a in W)), 1)]:
                                self.branch(("ucyc", wc, v2 << 1, zz))
                        # Restrict independent block products before convolving.
                        if not self.m.ref:
                            blocks = parts(f[0]) + [
                                1 << i for i in indices(f[1] & ~supp(f[0]))
                            ]
                            for j in range(1, len(blocks)):
                                block = sum(blocks[:j])
                                if not f[1] & block or not f[1] & ~block:
                                    continue
                                g = (tuple(a for a in f[0] if a & block), f[1] & block)
                                h = (
                                    tuple(a for a in f[0] if a & ~block),
                                    f[1] & ~block,
                                )
                                for tag in ("conv", "revconv"):
                                    self.push((tag, g, h))
                                    self.push((tag, h, g))
                        for z, b in choices:
                            self.push(("sub", W, lift(join(z, v))))
        if os.environ.get("R2_ENS"):
            simple = []
            for n in range(1, min(18, maximum // 2) + 1):
                if self.mode in ("two", "gen") and n % 2:
                    continue
                simple.extend([((), (1 << n) - 1), (even(list(range(n))), 1)])
            simple = list(dict.fromkeys(simple))
            for i, f in enumerate(simple):
                n = (supp(f[0]) | f[1]).bit_length()
                n += n % 2 if self.mode in ("two", "gen") else 0
                for g in simple[:i]:
                    ng = (supp(g[0]) | g[1]).bit_length()
                    if max(n, ng) > 8 and abs(n - ng) > 2:
                        continue
                    gz = shifted(g, n)
                    for prob in ("1/10", "1/4", "1/2", "3/4", "9/10"):
                        self.inverse(("mix", f, gz, prob))
            for seq in [simple[::2], simple[1::2], simple]:
                for start in range(min(5, len(seq))):
                    for step in (1, 2, 3):
                        group = seq[start : start + 3 * step : step]
                        if len(group) == 3:
                            self.inverse(("ensemble", tuple((f, "1/3") for f in group)))
        self.tops = smalltops

    def lifts(self, max_n):
        # Substitute independent labelled posterior blocks for 3 or 4 input slots.
        seeds = [
            ((), 3),
            ((3,), 1),
            ((), 7),
            ((5, 3), 1),
            ((7,), 1),
            ((3,), 5),
            ((), 15),
            ((9, 5, 3), 1),
            ((12, 3), 5),
            ((15,), 3),
        ]
        for base_f in seeds:
            base_f = decode_f(base_f)
            width = (supp(base_f[0]) | base_f[1]).bit_length()
            if self.mode in ("two", "gen") and width % 2:
                continue
            n = min(4, max_n // width)
            if n < 2:
                continue
            copies = [shifted(base_f, width * j) for j in range(n)]
            ws = space(tuple(a for w, v in copies for a in w))

            def lv(v):
                return sum(copies[j][1] for j in indices(v))

            def lift(w):
                return space(ws + tuple(lv(v) for v in w))

            mats = spaces(
                n, self.m.colors[:n] if self.mode not in ("two", "gen") else ("B",) * n
            )
            for t in mats:
                T = lift(t)
                if not self.m.ref:
                    self.push(("fiberpos", base_f, t))
                for (p, _), (q, _) in combinations(hyperplanes(t), 2):
                    self.push(("sub", lift(p), lift(q)))
                if self.mode == "inner" and t:
                    raw = tuple(a << 1 for a in T)
                    # Split independent copy supports BEFORE restoring the common label C.
                    parts_ = [tuple(v << 1 for v in T if v & b) for b in parts(T)]
                    self.push(("reflect", raw, tuple(parts_)))
                for w, v in hyperplanes(t):
                    f = flag(lift(w), lv(v))
                    self.inverse(("match", f, f))
                    for k, b in hyperplanes(w):
                        self.branch(("cyc", lift(w), lv(v), lift(k)))
                    if self.mode == "inner" and len(t) <= 3:
                        wc = join(tuple(z << 1 for z in lift(w)), 1)
                        for k, b in self.hyp(wc):
                            if 1 not in k:
                                self.branch(("ucyc", wc, lv(v) << 1, k))
                    if not self.m.ref:
                        choices = list(hyperplanes(w)) + [((), 0)]
                        for k, b in choices:
                            # Compare to all representatives in the lifted quotient.
                            z = lift(k)
                            for u in vectors(w):
                                for tag in ("cond", "revcond"):
                                    self.push((tag, lift(w), lv(v), z, lv(u)))
                        blocks = parts(f[0]) + [
                            1 << i for i in indices(f[1] & ~supp(f[0]))
                        ]
                        for b in blocks:
                            if not f[1] & b or not f[1] & ~b:
                                continue
                            f1 = (tuple(a for a in f[0] if a & b), f[1] & b)
                            f2 = (tuple(a for a in f[0] if a & ~b), f[1] & ~b)
                            for tag in ("conv", "revconv"):
                                self.push((tag, f1, f2))

    def paired_diagram(self):
        # Independent whole cyclic triples, with a global A/B orientation.
        todo = [()]
        seen = set()
        flags = {}
        for w in todo:
            for v in range(1, 16):
                if reduce(v, w) != v:
                    continue
                t = join(w, v)
                k = pair_key(t)
                if k not in seen:
                    todo.append(t)
                    seen.add(k)
                flags.setdefault(pair_key(w, v), (w, v))
        for t in todo:
            planes = list(hyperplanes(t))
            for (p, _), (q, _) in combinations(planes, 2):
                self.push(("psub", p, q))
        basic = []
        for w, v in flags.values():
            if pair_mask(supp(w) | v).bit_count() == 1:
                basic.append((w, v))
            for k, b in hyperplanes(w):
                self.branch(("pcyc", w, v, k))
            for z in set([()] + [k for k, b in hyperplanes(w)]):
                if z == w:
                    continue
                for shift in vectors(w):
                    for tag in ("pcond", "prevcond"):
                        self.push((tag, w, v, z, shift))
            if v & 3 and v & 12 and all(a & 3 == 0 or a & 12 == 0 for a in w):
                f = (tuple(a for a in w if a & 3), v & 3)
                g = (tuple(a for a in w if a & 12), v & 12)
                if reduce(f[1], f[0]) and reduce(g[1], g[0]):
                    for t in ("pconv", "prevconv"):
                        self.push((t, f, g))
                        self.push((t, g, f))
        for i, f in enumerate(basic):
            self.inverse(("pmatch", f))
            for g in basic[:i]:
                for p in ("1/4", "1/2", "3/4"):
                    self.inverse(("pmix", f, g, p))

    def hyp(self, w):
        return (
            list(hyperplanes(w))
            if len(w) <= 4
            else [(space(w[:j] + w[j + 1 :]), w[j]) for j in range(len(w))]
        )

    def shannon(self, w, unc, limit=6):
        w = space(w)
        if len(w) <= 1:
            return
        H = "usub" if unc else "sub"
        planes = (
            list(hyperplanes(w))
            if len(w) <= limit
            else [(space(w[:j] + w[j + 1 :]), w[j]) for j in range(len(w))]
        )
        for (z, _), (k, _) in combinations(planes, 2):
            self.push((H, z, k))
        if self.m.ref and not unc:
            for z, v in planes:
                self.push(("inc", z, v))

    def push(self, name):
        row = self.m.row(name, F(0), self.ab, F(0))
        key = tuple(sorted(row.items()))
        if row and key not in self.seen:
            self.seen.add(key)
            self.base.append((name, row))

    def top(self, w, unc):
        w = space(w)
        k = code_key(w, self.m.special if unc else self.m.colors)
        self.tops[k, unc] = w

    def track(self, f, g):
        w, v = f
        z, u = g
        self.top(join(space(w + z), v ^ u), False)
        self.top(join(w, v), False)

    def inverse(self, name):
        if (
            os.environ.get("R2_GENERAL")
            and self.mode in ("outer", "inner")
            and name[0] == "mix"
        ):
            self.inverse(("general", name[1], name[2]))
        m = self.m
        b = m.row(name, F(0), self.ab, F(0))
        d = diff(m.row(name, F(1), self.ab, F(1)), b)
        key = (
            "inverse",
            name[0] == "general",
            tuple(sorted(b.items())),
            tuple(sorted(d.items())),
        )
        if key in self.seen:
            return
        self.seen.add(key)
        self.invs.append((name, b, d))
        if name[0] in ("pmatch", "pmix", "ensemble"):
            return
        f, g = name[1:3]
        if name[0] != "match":
            self.track(f, g)
        if name[0] != "general":
            for z in (f, g):
                n = (supp(z[0]) | z[1]).bit_length()
                self.track(
                    z, shifted(z, n + (n % 2 if self.mode in ("two", "gen") else 0))
                )

    def branch(self, prefix):
        m = self.m
        b, x, s = (m.row(prefix + (i,), F(0), self.ab) for i in range(3))
        x, s = diff(x, b), diff(s, b)
        key = (
            "cyc",
            tuple(sorted(b.items())),
            tuple(sorted(x.items())),
            tuple(sorted(s.items())),
        )
        if key in self.seen:
            return
        if b == times(-1, goal) and x == xx and s == ss:
            return
        self.seen.add(key)
        self.brs.append((prefix, b, x, s))
        if prefix[0] not in ("rotate", "pcyc"):
            _, w, v, k = prefix
            self.top(join(w, v), prefix[0] in ("ucyc", "anycyc"))


class Program:
    def __init__(self, search, c, curve, general=None):
        self.s = search
        self.c = c
        self.curve = curve
        self.general = c + 1 if general is None else general
        self.rows = list(search.base)
        for name, b, d in search.invs:
            self.rows.append(
                (name, lin((1, b), (self.general if name[0] == "general" else c, d)))
            )
        for prefix, b, x, s in search.brs:
            for i, (a, bb) in enumerate(curve):
                self.rows.append((prefix + (i,), lin((1, b), (a, x), (bb, s))))
        if os.environ.get("R2_PEEL"):
            # A free coordinate outside the target must cancel in a conic proof.
            # Remove rows that can only give it one sign, then repeat.
            protected = set(search.m.primary()) | set(xx) | set(ss) | set(goal)
            from collections import defaultdict, deque

            pos = defaultdict(set)
            neg = defaultdict(set)
            for i, (_, r) in enumerate(self.rows):
                for k, v in r.items():
                    if k not in protected:
                        (pos if v > 0 else neg)[k].add(i)
            todo = deque(k for k in pos.keys() | neg.keys() if not pos[k] or not neg[k])
            removed = set()
            while todo:
                k = todo.popleft()
                kill = (pos[k] | neg[k]) - removed
                for i in kill:
                    removed.add(i)
                    for j, v in self.rows[i][1].items():
                        if j in protected:
                            continue
                        side = (pos if v > 0 else neg)[j]
                        side.discard(i)
                        if not side:
                            todo.append(j)
            self.rows = [row for i, row in enumerate(self.rows) if i not in removed]
        self.vars = sorted(
            set().union(
                *(r.keys() for _, r in self.rows), xx, ss, goal, search.m.primary()
            )
        )
        self.idx = idx = {k: i for i, k in enumerate(self.vars)}
        ii = []
        jj = []
        vv = []
        for i, (_, r) in enumerate(self.rows):
            for k, v in r.items():
                ii.append(i)
                jj.append(idx[k])
                vv.append(float(v))
        self.A = coo_matrix((vv, (ii, jj)), shape=(len(self.rows), len(idx))).tocsr()
        h = self.h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        h.setOptionValue("threads", 1)
        h.setOptionValue("solver", "simplex")
        h.setOptionValue("primal_feasibility_tolerance", 1e-8)
        h.setOptionValue("dual_feasibility_tolerance", 1e-8)
        inf = highspy.kHighsInf
        nv = len(idx)
        nr = len(self.rows)
        h.addVars(nv, np.full(nv, -inf), np.full(nv, inf))
        h.changeColCost(idx[-1], 1)
        h.setMaximize()
        self.cut = bool(os.environ.get("R2_CUT"))
        self.active = []
        self.loaded = set()
        if self.cut:
            initial = [
                i
                for i, (name, _) in enumerate(self.rows)
                if name[0] in ("x", "s", "pos", "match", "rotate")
                or (name[0] == "cyc" and not i % 20)
            ]
            self.load(initial)
        else:
            self.load(list(range(nr)))
        self.extra = 0

    def load(self, ids):
        a = self.A[ids].tocsr()
        self.h.addRows(
            len(ids),
            np.zeros(len(ids)),
            np.full(len(ids), highspy.kHighsInf),
            len(a.data),
            a.indptr,
            a.indices,
            a.data,
        )
        self.active.extend(ids)
        self.loaded.update(ids)

    def solve(self, norm, second=None):
        h = self.h
        if self.extra:
            h.deleteRows(
                self.extra,
                np.arange(
                    len(self.active), len(self.active) + self.extra, dtype=np.int32
                ),
            )
        conditions = (
            [(norm, 1)] if second is None else [(xx, float(norm)), (ss, float(second))]
        )
        while True:
            for vec, val in conditions:
                h.addRow(
                    val,
                    val,
                    len(vec),
                    np.array([self.idx[k] for k in vec], np.int32),
                    np.array(list(vec.values()), dtype=float),
                )
            self.extra = len(conditions)
            h.run()
            if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
                if self.cut and len(self.loaded) < len(self.rows):
                    h.deleteRows(
                        self.extra,
                        np.arange(
                            len(self.active),
                            len(self.active) + self.extra,
                            dtype=np.int32,
                        ),
                    )
                    self.load(
                        [i for i in range(len(self.rows)) if i not in self.loaded]
                    )
                    continue
                raise RuntimeError(str(h.getModelStatus()))
            sol = h.getSolution()
            if self.cut:
                vals = self.A @ np.asarray(sol.col_value)
                inds = np.flatnonzero(vals < -2e-7)
                missing = [int(i) for i in inds if i not in self.loaded]
                if missing:
                    h.deleteRows(
                        self.extra,
                        np.arange(
                            len(self.active),
                            len(self.active) + self.extra,
                            dtype=np.int32,
                        ),
                    )
                    take = sorted(missing, key=lambda i: vals[i])[:700]
                    self.load(take)
                    continue
            return h.getObjectiveValue(), sol.row_dual[-self.extra :], sol

    def exact(self, norm, tag, target=None):
        _, _, sol = self.solve(norm)
        for eps in (1e-8, 1e-10, 1e-12):
            ids = [
                self.active[i]
                for i, w in enumerate(sol.row_dual[: len(self.active)])
                if w < -eps
            ]
            try:
                bound, dual = recover_dual(self.rows, norm, ids)
                break
            except (ValueError, AssertionError):
                continue
        else:
            raise ValueError(f"cannot recover {tag}")
        return dict(
            id=tag,
            mode=self.s.mode,
            bound=str(bound),
            target=target,
            weights=[(n, str(w)) for n, w in dual],
        )


def hull(points):
    out = []
    for a, b in sorted(set(points)):
        if out and (out[-1][1] <= b or out[-1][0] == a):
            continue
        while len(out) > 1:
            x, y = out[-2]
            u, v = out[-1]
            if (v - y) * (a - u) < (b - v) * (u - x):
                break
            out.pop()
        out.append((a, b))
    return out


def save_support(p, sol, path):
    chosen = [
        p.rows[p.active[i]][0]
        for i, v in enumerate(sol.row_dual[: len(p.active)])
        if v < -1e-8
    ]
    with open(path, "a") as f:
        for name in chosen:
            if name[0] in ("cyc", "ucyc", "pcyc", "anycyc", "rotate"):
                name = name[:-1]
            f.write(json.dumps(name) + "\n")


def stored_names(source, mode):
    path = Path(source)
    if path.is_file() and path.suffix == ".json":
        names = set()
        for e in json.loads(path.read_text())["identities"]:
            if e["mode"] != mode:
                continue
            for name, _ in e["weights"]:
                if name[0] in ("cyc", "ucyc", "pcyc", "anycyc", "rotate", "proxycyc"):
                    name = name[:-1]
                names.add(freeze(name))
        return sorted(names, key=repr)
    return [
        freeze(json.loads(line))
        for line in set(Path(source + mode).read_text().splitlines())
    ]


def populate(s):
    pre = os.environ.get("R2_FROM")
    if not pre or s.mode not in ("outer", "inner"):
        return s
    for n in stored_names(pre, s.mode):
        if n[0] in ("cyc", "ucyc", "pcyc", "anycyc", "rotate"):
            s.branch(n)
        elif n[0] in ("pmix", "pmatch", "mix", "match", "ensemble", "general"):
            s.inverse(n)
        else:
            s.push(n)
    return s


def iterate(args):
    O = populate(Search("outer", args.cap, args.large, args.depth))
    I = populate(Search("inner", args.cap, args.large, args.depth))
    c = F(args.start)
    curve = [(c, c)]
    if args.resume:
        source = json.loads(Path(args.resume).read_text())
        c = F(source["c"])
        curve = [tuple(map(F, p)) for p in source["curve"]]
    for it in range(args.steps):
        op = Program(O, float(c), [(float(a), float(b)) for a, b in curve])
        co, _, osol = op.solve(O.m.primary())
        if os.environ.get("R2_POOL"):
            save_support(op, osol, os.environ["R2_POOL"] + "outer")
        ip = Program(I, float(c), [(float(a), float(b)) for a, b in curve])
        from math import ceil

        den = args.grid

        def grid(z):
            return F(ceil((z + args.slack) * den), den)

        seeds = sorted(
            set(
                [
                    0.0001,
                    0.001,
                    0.005,
                    0.01,
                    0.025,
                    0.05,
                    0.1,
                    0.2,
                    0.3,
                    0.4,
                    0.5,
                    0.6,
                    0.7,
                    0.8,
                    0.9,
                    0.95,
                    0.975,
                    0.99,
                    0.995,
                    0.999,
                    0.9999,
                ]
            )
        )
        if os.environ.get("R2_FAST"):
            seeds = [
                0.01,
                0.07,
                0.17,
                0.27,
                0.39,
                0.5,
                0.61,
                0.72,
                0.84,
                0.93,
                0.98,
                0.997,
            ]
        found = {}

        def sample(t):
            _, (a, b), solution = ip.solve(t, 1 - t)
            found[t] = (a, b)
            if os.environ.get("R2_POOL"):
                save_support(ip, solution, os.environ["R2_POOL"] + "inner")

        for t in seeds:
            sample(t)
        for _ in range(0 if os.environ.get("R2_FAST") else 2):
            new = []
            keys = sorted(found)
            for u, v in zip(keys, keys[1:]):
                a, b = found[u]
                d, e = found[v]
                if abs(a - d) + abs(b - e) < 0.0001:
                    continue
                mid = (
                    (e - b) / (a - b - d + e)
                    if abs(a - b - d + e) > 1e-9
                    else (u + v) / 2
                )
                if u + 1e-6 < mid < v - 1e-6:
                    new.append(mid)
            for t in new:
                sample(t)
        curve = hull(
            [(grid(a), grid(b)) for a, b in found.values() if a > 0.05 and b > 0.05]
        )
        if len(curve) > args.points:
            chosen = np.linspace(0, len(curve) - 1, args.points).round().astype(int)
            curve = [curve[j] for j in chosen]
        c = grid(co)
        out = dict(c=str(c), curve=[[str(a), str(b)] for a, b in curve])
        Path(args.progress).write_text(json.dumps(out))
        print(
            it,
            "new ceiling",
            float(c),
            "curve",
            len(curve),
            "middle",
            curve[len(curve) // 2],
            flush=True,
        )


def repair(args):
    O = populate(Search("outer", args.cap, args.large, args.depth))
    I = populate(Search("inner", args.cap, args.large, args.depth))
    source = json.loads(Path(args.resume).read_text())
    c = F(source["c"])
    curve = [tuple(map(F, p)) for p in source["curve"]]
    from math import ceil

    for it in range(100):
        p = Program(I, float(c), [(float(a), float(b)) for a, b in curve])
        factors = [p.solve(lin((a, xx), (b, ss)))[0] for a, b in curve]
        co = Program(O, float(c), [(float(a), float(b)) for a, b in curve]).solve(
            O.m.primary()
        )[0]
        print("repair", it, float(c), co, max(factors), flush=True)
        if max(factors) < 0.999999 and co < float(c) - 1e-6:
            break
        curve = [
            tuple(
                F(ceil(float(v) * max(1.0, f * 1.002) * 10000 - 1e-9), 10000)
                for v in pair
            )
            if f >= 0.999999
            else pair
            for pair, f in zip(curve, factors)
        ]
        if float(c) <= co + 1e-6:
            c = F(ceil((co + 0.01) * 10000), 10000)
    else:
        raise ValueError("repair convergence")
    Path(args.progress).write_text(
        json.dumps(dict(c=str(c), curve=[[str(a), str(b)] for a, b in curve]))
    )


def extract(args):
    source = json.loads(Path(args.resume).read_text())
    c = F(source["c"])
    curve = [tuple(map(F, p)) for p in source["curve"]]
    data = dict(c=str(c), curve=source["curve"], identities=[])
    if args.mode not in ("bootstrap", "all"):
        data = json.loads(Path(args.output).read_text())
        c = F(next(e["bound"] for e in data["identities"] if e["id"] == "outer"))
    else:
        for mode in ("outer", "inner"):
            s = populate(Search(mode, args.cap, args.large, args.depth))
            p = Program(s, c, curve)
            if mode == "outer":
                e = p.exact(s.m.primary(), "outer")
                print("outer", float(F(e["bound"])), flush=True)
                assert F(e["bound"]) < c
                data["identities"].append(e)
            else:
                for i, (a, b) in enumerate(curve):
                    norm = lin((a, xx), (b, ss))
                    e = p.exact(norm, "branch" + str(i), i)
                    print(i, float(F(e["bound"])), flush=True)
                    assert F(e["bound"]) < 1
                    data["identities"].append(e)
        c = F(data["identities"][0]["bound"])
        Path(args.output).write_text(json.dumps(data, separators=(",", ":")))
    for mode in ("gen", "one", "two", "kl") if args.mode == "all" else [args.mode]:
        if mode == "bootstrap":
            continue
        s = populate(Search(mode, args.cap, args.large, args.depth))
        general = (
            next((F(e["bound"]) for e in data["identities"] if e["id"] == "gen"), c + 1)
            if mode != "gen"
            else c + 1
        )
        e = Program(s, c, curve, general).exact(s.m.primary(), mode)
        print(mode, float(F(e["bound"])), flush=True)
        old = next((x for x in data["identities"] if x["id"] == mode), None)
        if old is None or F(old["bound"]) > F(e["bound"]):
            data["identities"] = [x for x in data["identities"] if x["id"] != mode] + [
                e
            ]
            Path(args.output).write_text(json.dumps(data, separators=(",", ":")))


def polish(args):
    """Reuse a saved proof menu and improve each target along its current slope."""
    from math import ceil

    source = json.loads(Path(args.resume).read_text())
    c = float(F(source["c"]))
    curve = [tuple(float(F(v)) for v in pair) for pair in source["curve"]]
    programs = []
    for mode in ("outer", "inner"):
        s = Search.empty(mode)
        for n in stored_names(args.resume, mode):
            if n[0] in ("cyc", "ucyc", "pcyc", "anycyc", "rotate"):
                s.branch(n)
            elif n[0] in ("mix", "match", "ensemble", "general", "pmix", "pmatch"):
                s.inverse(n)
            else:
                s.push(n)
        programs.append(populate(s))
    outer, inner = programs
    denominator = args.grid
    for step in range(args.steps):
        p = Program(inner, c, curve)
        ratios = [p.solve(lin((a, xx), (b, ss)))[0] for a, b in curve]
        new = Program(outer, c, curve).solve(outer.m.primary())[0]
        if max(ratios) < 1 - 1e-7 and new < c - 1e-7:
            result = dict(
                c=str(F(str(c))),
                curve=[[str(F(str(a))), str(F(str(b)))] for a, b in curve],
            )
            Path(args.progress).write_text(json.dumps(result))
        print(step, c, new, max(ratios), flush=True)
        c = ceil((new + args.slack) * denominator) / denominator
        curve = [
            tuple(
                ceil(v * (ratio + args.slack / 5) * denominator) / denominator
                for v in pair
            )
            for pair, ratio in zip(curve, ratios)
        ]


def comparison(args):
    """Cap physical copies per marginal, including replicas and each reference."""
    source = json.loads(Path(args.resume).read_text())
    curve = [tuple(float(F(v)) for v in ab) for ab in source["curve"]]
    record = {e["id"]: float(F(e["bound"])) for e in source["identities"]}
    s = Search(args.mode, args.cap, args.large, args.depth)

    def arity(name):
        tag, *a = name

        def size(f):
            return (supp(f[0]) | f[1]).bit_count()

        if tag in ("sub", "usub"):
            return (supp(a[0]) | supp(a[1])).bit_count()
        if tag == "inc":
            return size((a[0], a[1]))
        if tag == "pos":
            return supp(a[0]).bit_count()
        if tag in ("cond", "revcond"):
            return size((a[0], a[1]))
        if tag in ("conv", "revconv", "bridge"):
            return (supp(a[0][0]) | a[0][1] | supp(a[1][0]) | a[1][1]).bit_count()
        if tag in ("klpos", "klplus"):
            return size(a[0])
        if tag == "klflag":
            return size((a[1], a[0][1]))
        if tag in ("match", "mix", "general"):
            f, g = a[:2]
            sf, sg = size(f), size(g)
            return max(
                sf + sg,
                (2 * max(sf, sg) if tag != "general" else 0),
                max(sf, sg) + int(s.m.ref),
            )
        if tag == "ensemble":
            return 2 * max(size(f) for f, p in a[0])
        if tag == "cyc":
            return max(size((a[0], a[1])), size(flag(a[0], a[1])) + int(s.m.ref))
        raise ValueError(tag)

    old = s.base, s.invs, s.brs
    for limit in (6, 8, 10) if args.mode == "kl" else (6, 7, 8):
        s.base, s.invs, s.brs = (
            [t for t in family if arity(t[0]) <= limit] for family in old
        )
        p = Program(s, record["outer"], curve, record["gen"])
        bound = p.solve(s.m.primary())[0]
        multiplier = max(s.m.tilt, 1 - s.m.tilt) / min(s.m.tilt, 1 - s.m.tilt)
        print(
            "comparison",
            args.mode,
            limit,
            "tilt",
            s.m.tilt,
            "objective",
            bound,
            "reported scale",
            1 + bound * float(multiplier)
            if args.mode == "kl"
            else bound / (2 if args.mode == "one" else 1),
            flush=True,
        )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "action", choices=["iterate", "repair", "extract", "comparison", "polish"]
    )
    ap.add_argument(
        "--mode", default="all", choices=["all", "bootstrap", "gen", "one", "two", "kl"]
    )
    ap.add_argument("--cap", type=int, default=3)
    ap.add_argument("--large", type=int, default=8)
    ap.add_argument("--depth", type=int, default=4)
    ap.add_argument("--steps", type=int, default=16)
    ap.add_argument("--points", type=int, default=12)
    ap.add_argument("--slack", type=float, default=0.004)
    ap.add_argument("--grid", type=int, default=1000)
    ap.add_argument("--start", default="10")
    ap.add_argument("--resume")
    ap.add_argument("--progress", default="r2_frontier.json")
    ap.add_argument("--output", default="r2_candidate_weights.json")
    args = ap.parse_args()
    {
        "iterate": iterate,
        "repair": repair,
        "extract": extract,
        "comparison": comparison,
        "polish": polish,
    }[args.action](args)
