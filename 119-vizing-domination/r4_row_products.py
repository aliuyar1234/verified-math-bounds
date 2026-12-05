"""Products of two nonnegative row slacks within the same carrier bin."""

from collections import defaultdict
from fractions import Fraction as F
from r2_certificates import Expr
from r3_bins import edges
from r4_local_moments import RAW, ERRORS
from r4_select import index


def slacks(y, f, z, lo, hi):
    clean = [
        {"p": 1, "": -lo},
        {"": hi, "p": -1},
        {"": y, "a": -1, "b": -1},
        {"b": 1, "i": -1},
        {"": f, "w": -1, "p": -1},
        {"": f, "w": -1, "Y": -1},
    ]
    errors = [
        {"": z, "C": 1, "B": 1, "i": -1},
        {"": f, "C": 1, "w": -2, "b": -1, "O": -1, "D": -1},
        {"p": 1, "L": 1, "Y": -1},
        {"": 1 + z, "D": 1, "O": 1, "a": -1, "p": -2},
        {"i": 1, "B": -1},
    ]
    return clean, errors


def add(m, bins):
    ix = defaultdict(list)
    for i, n in enumerate(m.names):
        ix[n].append(i)
    for side in (0, 1):

        def g(n):
            i = index(ix, n, 0 if n in ("x", "y") else side)
            return Expr(m, {i: F(1)}, *m.bounds[i])

        y = g("x" if side else "y").hi
        f = g("f").hi
        z = g("z").hi
        for c in "abw":
            for j, (lo, hi) in enumerate(zip(edges(bins), edges(bins)[1:])):
                st = f"bin_{c}{j}_"
                h = lambda n: g(st + n)
                p = h("b") + h("w") - h("C") - h("loss")
                mass = dict(
                    a=h("a"),
                    b=h("b") - h("dup"),
                    w=h("w") - h("O"),
                    p=p,
                    i=h("inc"),
                    Y=g("r4_" + st + "Y"),
                    C=h("C"),
                    B=h("bad"),
                    D=h("dup"),
                    O=h("O"),
                    L=h("loss"),
                )
                known = c == "a" or j > 0
                table = {}
                if known:
                    table["", ""] = h("N")
                for k, v in mass.items():
                    table["", k] = table[k, ""] = v
                for a in RAW:
                    for b in RAW + ERRORS:
                        if (a, b) not in table:
                            table[a, b] = table[b, a] = g("r4_local_" + st + a + b)
                clean, err = slacks(y, f, z, lo, hi)
                for k, left in enumerate(clean):
                    for right in clean[k + 1 :] + err:
                        const = left.get("", 0) * right.get("", 0)
                        if const and not known:
                            continue
                        co = defaultdict(int)
                        for a, x in left.items():
                            for b, v in right.items():
                                if x * v:
                                    co[a, b] += x * v
                        m.ge(
                            sum(
                                coeff * table[key] for key, coeff in co.items() if coeff
                            ),
                            0,
                        )
    return m
