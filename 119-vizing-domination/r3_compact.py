"""Equivalent rational LP after eliminating fixed and explicitly expanded products."""

from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache
from r2_certificates import LP, EmptyBox


def compact(m, keep_t=True):
    elementary = {}
    rewrite = {}
    for i, (a, b) in m.factors.items():
        if (
            len(a) == len(b) == 1
            and -1 not in a
            and -1 not in b
            and next(iter(a.values())) == next(iter(b.values())) == 1
        ):
            elementary[tuple(sorted((next(iter(a)), next(iter(b)))))] = i
        else:
            rewrite[i] = (a, b)
    out = LP()
    indices = {}
    for i, (lo, hi) in enumerate(m.bounds):
        if i not in rewrite and (lo != hi or (keep_t and i == 0)):
            indices[i] = len(out.bounds)
            out.bounds.append((lo, hi))
            out.names.append(m.names[i])

    def add(d, sub, c):
        for j, v in sub.items():
            d[j] += v * c

    @lru_cache(None)
    def expr(i):
        if i == -1:
            return {-1: F(1)}
        lo, hi = m.bounds[i]
        if i in indices:
            return {indices[i]: F(1)}
        if lo == hi:
            return {-1: lo}
        a, b = rewrite[i]
        d = defaultdict(F)
        for u, au in a.items():
            for v, bv in b.items():
                c = au * bv
                if u == -1:
                    add(d, expr(v), c)
                elif v == -1:
                    add(d, expr(u), c)
                elif m.bounds[u][0] == m.bounds[u][1]:
                    add(d, expr(v), c * m.bounds[u][0])
                elif m.bounds[v][0] == m.bounds[v][1]:
                    add(d, expr(u), c * m.bounds[v][0])
                else:
                    add(d, expr(elementary[tuple(sorted((u, v)))]), c)
        return {k: v for k, v in d.items() if v}

    rows = {}

    def push(d):
        c = d.pop(-1, F(0))
        key = tuple(sorted((k, v) for k, v in d.items() if v))
        if not key:
            if c < 0:
                raise EmptyBox("constant row", c)
            return
        scale = abs(key[0][1])
        c /= scale
        key = tuple((k, v / scale) for k, v in key)
        if key not in rows or c < rows[key]:
            rows[key] = c

    for row in m.rows:
        d = defaultdict(F)
        for i, v in row.items():
            add(d, expr(i), v)
        push(d)
    for i in rewrite:
        lo, hi = m.bounds[i]
        d = expr(i).copy()
        d[-1] = d.get(-1, 0) - lo
        push(d)
        d = {j: -v for j, v in expr(i).items()}
        d[-1] = d.get(-1, 0) + hi
        push(d)
    out.rows = [dict(list(key) + [(-1, c)]) for key, c in rows.items()]
    out.orig = indices
    out.reconstruct = lambda vals: [
        sum(c * (1 if j < 0 else vals[j]) for j, c in expr(i).items())
        for i in range(len(m.bounds))
    ]
    return out
