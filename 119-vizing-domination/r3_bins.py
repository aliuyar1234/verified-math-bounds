"""Linear outer counts conditional on a row's capacity-two core weight."""

from fractions import Fraction as F


def edges(n):
    return [F(i, 2 * n) for i in range(n + 1)] + [F(1)]


def add_bins(m, q, r, cell, reverse, n=6, incidence=True):
    K = q["x"]
    y = q["y"]
    f = q["f"]
    T = q["limit"]
    # Numerical box endpoints here are rational upper bounds on physical quantities.
    point = edges(n)
    rows = []
    for group in "abw":
        for j, (lo, hi) in enumerate(zip(point, point[1:])):
            stem = "bin_" + group + str(j) + "_"

            def v(name, up):
                x = m.var(stem + name, 0, up)
                return x

            A, B, W = [v(k, cell(group, k).hi) for k in "abw"]
            C = v("C", q["cparts"]["abw".index(group)].hi)
            O = v("O", q["O"].hi)
            dup = v("dup", q["dup"].hi)
            loss = v("loss", q["loss"].hi)
            S = B + W - C - loss
            mu = v("phi", q["phi"].hi)
            Z = v("zw", W.hi)
            a, b, w = [v("mu" + k, u.hi / 2) for k, u in zip("abw", (A, B, W))]
            for cost, tot in zip((a, b, w), (A, B, W)):
                m.ge(tot / 2, cost)
            m.ge(lo * mu + (C + loss) / 2 + (hi - lo) * mu, b + w)
            m.ge(b + w, lo * mu)
            m.ge(y.hi * mu + dup / 2, a + b)
            m.ge(f.hi * mu + (C + O) / 2, 2 * w + b)
            m.ge(f.hi * mu, w - O / 2)
            m.ge(W, O)
            m.ge(S, 0)
            m.ge(hi * W + f.hi * (C + loss + O), Z)
            m.ge(f.hi * W, Z)
            N = None
            if group == "a" or lo:
                N = v("N", K.hi if group == "a" else T / lo)
                m.ge(S, lo * N)
                m.ge(hi * N, S)
                m.ge(N / 2, mu)
                m.ge(y.hi * N + dup, A + B)
                m.ge(f.hi * N + C + O, 2 * W + B)
                m.ge(f.hi * N, S + W - O)
                for g in [F(i, 6) for i in range(7)]:
                    m.ge(Z, 2 * g * (W - O) - g * g * N)
            if incidence:
                I = v("inc", B.hi)
                bad = v("bad", min(B.hi, q["B"].hi))
                ja, jb, jw = [
                    v("inc" + k, y.hi * u.hi) for k, u in zip("abw", (A, B, W))
                ]
                m.ge(B, I)
                m.ge(I, bad)
                if N is not None:
                    m.ge(q["z"].hi * N + C + bad, I)
                m.ge(y.hi * I, ja)
                m.ge(y.hi * A, ja)
                m.ge(y.hi * B, jb)
                m.ge(y.hi * W, jw)
                m.ge(y.hi * (I + dup), ja + jb)
                m.ge(f.hi * I + y.hi * (C + O), 2 * jw + jb)
                m.ge(hi * I + y.hi * (C + loss), jb + jw)
                m.ge(jb + jw, lo * I)
            else:
                I = bad = ja = jb = jw = None
            rows.append(
                dict(
                    group=group,
                    I=I,
                    bad=bad,
                    ja=ja,
                    jb=jb,
                    jw=jw,
                    N=N,
                    lo=lo,
                    hi=hi,
                    A=A,
                    B=B,
                    W=W,
                    C=C,
                    O=O,
                    dup=dup,
                    loss=loss,
                    S=S,
                    mu=mu,
                    a=a,
                    b=b,
                    w=w,
                    Z=Z,
                )
            )

    def total(n):
        return sum(r[n] for r in rows)

    eq = m.equal
    ge = m.ge
    for group, ci in zip("abw", q["cparts"]):
        subset = [s for s in rows if s["group"] == group]
        for j in "abw":
            eq(sum(s[j.upper()] for s in subset), cell(group, j))
        eq(sum(s["C"] for s in subset), ci)
        if group == "a":
            eq(sum(s["N"] for s in subset), K)
    for k, j in [
        ("O", "O"),
        ("dup", "dup"),
        ("loss", "loss"),
        ("mu", "phi"),
        ("Z", "zw_param"),
        ("a", "mu_a_param"),
        ("b", "mu_b_param"),
    ]:
        eq(total(k), q[j])
    eq(total("a") + total("b") + total("w"), q["mu"])
    for k, j in [("A", "Pa"), ("B", "Pb"), ("W", "Pw")]:
        ge(q[j], sum(s["lo"] * s[k] for s in rows))
        ge(sum(s["hi"] * s[k] for s in rows), q[j])

    if incidence:
        eq(total("I"), q["base_I"])
        eq(total("ja"), q["inc_a"])
        eq(total("jb"), q["inc_b"])
        eq(total("jw"), q["inc_w"])
        ge(2 * q["A"], total("bad"))
        ge(q["B"] - q["base_F0"] - q["dup"], total("bad"))
