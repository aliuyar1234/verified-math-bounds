"""Sharp mass-only overlap bounds for two row statistics sharing a pointwise cap."""

from collections import defaultdict
from fractions import Fraction as F
from r2_certificates import Expr
from r4_select import index


def add(m, bins=2):
    ix = defaultdict(list)
    for i, n in enumerate(m.names):
        ix[n].append(i)

    def get(n, s):
        i = index(ix, n, s)
        return Expr(m, {i: F(1)}, *m.bounds[i])

    grid = [F(i, 8) for i in range(1, 8)]

    def cut(cap, a, b, moment, extra=0):
        for h in grid:
            m.ge(cap * (h * h * a + (1 - h) ** 2 * b) + extra, moment)

    for s in (0, 1):
        g = lambda n: get(n, s)
        y = get("x" if s else "y", 0)
        f = g("f")
        z = g("z")
        slack = 2 * f.hi * y.hi / (2 * f.hi + y.hi) if f.hi + y.hi else 0
        # The first four bounds are evaluated on every bin independently.
        for cl in "abw":
            for j in range(bins + 1):
                stem = f"bin_{cl}{j}_"
                h = lambda n: g(stem + n)
                v = lambda n: g("r4_" + stem + n)
                a, b, w, C, O, D, I = map(h, ("a", "b", "w", "C", "O", "dup", "inc"))
                core = b + w - C - h("loss")
                cut(y, a, I, h("inca"))
                cut(y, a, v("v"), v("va"))
                for mass, own_w in [
                    (core, v("Pw")),
                    (v("e"), v("ew")),
                    (v("Y"), v("Yw")),
                ]:
                    cut(f, w - O, mass, own_w, f.hi * O)
                for mass, own_w in [(I, h("incw")), (v("v"), v("vw"))]:
                    cut(f, 2 * (w - O), mass, 2 * own_w, slack * C + 2 * y.hi * O)
                # The full-core inequality uses 2p_q<=f+b+O and a+b<=y+D.
                cut(1 + z, a, 2 * core, 2 * v("Pa"), y.hi * (D + O))

        def mm(u, v):
            name = "r4_moment_" + u + v
            return g(name if name in ix else "r4_moment_" + v + u)

        for tag, S in [("b", g("b") - g("dup")), ("i", g("I")), ("v", g("bs"))]:
            cut(y, g("a"), S, mm("a", tag))
        for tag, S in [
            ("p", g("S")),
            ("r", g("S3")),
            ("s", g("S4")),
            ("e", g("iso")),
            ("Y", g("Y")),
        ]:
            cut(f, g("w") - g("O"), S, mm("w", tag))
    return m
