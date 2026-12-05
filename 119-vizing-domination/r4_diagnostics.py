"""Read the immutable Round 3 rational points and evaluate the new rows exactly."""

from collections import defaultdict
from fractions import Fraction as F
import r3_certificates as r3
import r3_min_witness
import r3_witness_data


def named(data):
    t, x = F(data.T), F(data.X)
    pins = {(n, s): (F(v), F(v)) for n, v in data.ANCHORS.items() for s in (0, 1)}
    model = r3.make((x,) * 4, t, pins, t, True, generations=data.PERIOD_END)
    values = [F(data.RATIONALS[i]) for i in data.INDICES]
    assert len(values) == len(model.names)
    out = defaultdict(list)
    for n, v in zip(model.names, values):
        out[n].append(v)
    return out


def verify():
    for d in (r3_min_witness, r3_witness_data):
        by = named(d)
        violations = []
        for s in (0, 1):
            v = lambda n: by[n][s]
            y = F(d.X)
            z = v("z")
            f = v("f")
            L = v("L")
            for k in "abw":
                for j in range(7):
                    pref = f"bin_{k}{j}_"
                    a, b, w, cc, o, du, I, bad, ja, jb, jw = [
                        v(pref + n)
                        for n in (
                            "a",
                            "b",
                            "w",
                            "C",
                            "O",
                            "dup",
                            "inc",
                            "bad",
                            "inca",
                            "incb",
                            "incw",
                        )
                    ]
                    cr = cc + bad
                    margins = (
                        jw - f * I - y * o,
                        ja - z * a - y * cr,
                        jb - z * b - y * cr - (y - z) * du,
                        jw - z * w - f * cr - (y - z) * o,
                        ja + jb + jw - z * (a + b + w) - L * cr - y * (o + du) / 2,
                    )
                    for i, value in enumerate(margins, 1):
                        if value > 0:
                            violations.append((value, s, pref, i))
        assert violations
        val, s, bin_id, j = max(violations)
        print(
            "old point",
            d.T,
            "violations",
            len(violations),
            "max gap",
            val,
            "side",
            s,
            bin_id,
            "row",
            j,
            flush=True,
        )


def check_intermediate_point():
    import r4_earlier_point as data
    from r4_model import make
    from r4_exchange import add
    from r4_replay import check

    t, x = F(data.T), F(data.X)
    pins = {(n, s): (F(q), F(q)) for n, q in data.ANCHORS.items() for s in (0, 1)}
    model = add(make((x,) * 4, t, pins), t)
    values = [F(q) for q in data.VALUES]
    check(model, values)
    by = defaultdict(list)
    for n, v in zip(model.names, values):
        by[n].append(v)
    g = lambda n: by["bin_w0_" + n][0]
    z = by["z"][0]
    overlap_gap = g("inca") - x * (g("a") + g("inc")) / 4
    joint_gap = (
        g("inca")
        + g("incb")
        - z * (g("a") + g("b"))
        - x * (g("C") + g("bad"))
        - (x - z) * g("dup")
    )
    assert overlap_gap > F(1, 1000) and joint_gap > F(1, 200)
    print(
        "earlier Round 4 point",
        t,
        "x=y",
        x,
        "w0 exact overlap violation > 1/1000, joint violation > 1/200",
        flush=True,
    )


if __name__ == "__main__":
    verify()
    check_intermediate_point()
