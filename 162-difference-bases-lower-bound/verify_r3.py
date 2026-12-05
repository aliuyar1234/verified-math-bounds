"""Round 3 certificate; all proof decisions use stdlib integers or Fractions."""

import sys
import gzip
import json
from fractions import Fraction as F
from pathlib import Path
from maximum_r3 import JointMaximum, ONE
from pruned_r3 import pruned_cap, overlap_caps
from support_r3 import support_caps
from arc_majorant_r2 import majorants
from antipode_r3 import pole_bounds, split_bound, spectral_obstruction
import verify_r1 as r1
import verify_r2 as r2

C = F("2.43448275")
RESTRICTED = F("2.4347")


def exclusion(c, kind, radii, pole=F(0)):
    count = 0
    used = {}
    for i in range(50):
        left, right = F(i, 50), F(i + 1, 50)
        polys = majorants(c, right) if kind in ("short", "line") else []
        extra = None
        factor = 2 if kind in ("short", "line") else 1
        if kind == "line":
            polys = polys + overlap_caps(c)
            extra = pruned_cap(c)
        if kind == "diameter":
            extra = support_caps(c, right)
        for radius in radii:
            test = JointMaximum(c, factor, F(radius), left, right, pole, polys, extra)
            try:
                n = test.prove()
            except ArithmeticError as err:
                if not str(err).startswith("unresolved soft maximum"):
                    raise
                continue
            count += n
            used[radius] = used.get(radius, 0) + 1
            break
        else:
            raise ArithmeticError(f"unclosed {kind} {c} branch {i}")
    scope = f", pole <= {pole}" if kind == "double" else ""
    print(f"{kind} cost > {c}{scope}: {count} boxes, radii {used}", flush=True)


def decimal_bound(value, digits, upper):
    scale = 10**digits
    n = (
        -((-value.numerator * scale) // value.denominator)
        if upper
        else value.numerator * scale // value.denominator
    )
    return f"{n // scale}.{n % scale:0{digits}d}"


def controls():
    r1.require(2 * r1.certify_period()[0] - 1 > F(".398"), "short-lag gap")
    r1.require(
        2 * (1 - r1.sinc_at_mode(1)) * (1 + F(1, 2000)) > RESTRICTED,
        "finite Leech covers every n <= 1000",
    )
    for radius, ratio in [
        (".0001", ".015"),
        (".001", ".02"),
        (".002", ".02"),
        (".005", ".05"),
    ]:
        r1.require(
            split_bound(F("2.434654377"), F(".4"), F(radius), F(radius), F(ratio)) > 0,
            "diffuse antipodal split certificate",
        )
    c = F("2.4345")
    r1.require(
        F(".05312") == spectral_obstruction() and pole_bounds(c) < F(".053745"),
        "spectral pole bracket",
    )
    from antipode_r3 import all_remote_poles

    r1.require(
        spectral_obstruction(all_poles=True) == F(".06168")
        and all_remote_poles(c) < F(".063708")
        and all_remote_poles(F("2.434654377")) < F(".064436"),
        "all remote real wells",
    )
    # Third-point obstruction: maximum mass of a radius-.05 arc.
    T = JointMaximum(c, 1, F(".023"), F(0), F(1))
    A = F(T.arc(ONE // 20), ONE)
    D = F(T.d, ONE)
    from verify_r2 import d_lower

    third = D * (2 * A / F(".001732") + 1 / d_lower(F(".05")))
    r1.require(
        third < F(".006999") and A < F(".417"), "antipodal third-point exclusion"
    )
    print(
        f"PSD-only pole witness 0.05312. Third-point pole cap {decimal_bound(third, 8, True)}.",
        flush=True,
    )
    from forced_r3 import check

    for s, cost, p in check():
        print(
            f"Feasible doubled profile: pole >= {decimal_bound(p, 9, False)}, cost <= {decimal_bound(cost, 9, True)}",
            flush=True,
        )
    from maximum_r2 import Maximum

    old_c = F("2.434481")
    old = Maximum(
        old_c, 2, F(".0101"), F(0), F(1, 50), majorants=majorants(old_c, F(1, 50))
    )
    r1.require(
        not old.covers(40231688041099, 40231698756134, 0, 56838156), "old limiting box"
    )
    r2.finite_controls(C)
    data = json.loads(
        gzip.decompress(
            Path(__file__).with_name("r1_primal_witnesses.json.gz").read_bytes()
        )
    )
    from antipode_r3 import frozen_neighbor_checks

    neighbor = frozen_neighbor_checks(data)
    Llo, Lhi = (2 * z for z in r1.certify_period())
    r1.require(Lhi - 1 - F(".05") < Llo / 4, "third-sample weight at most one")
    r1.require(
        neighbor[0] - F(".001732") > F(".02510")
        and neighbor[1] - F(".001732") > F(".02341"),
        "three-sample TV separation",
    )
    print(
        "Every surviving projection at 2.43450 is TV-separated from both frozen profiles.",
        flush=True,
    )
    # These imports use pure integer scoring on the frozen arrays. Suppress
    # the optional NumPy import in the inherited candidate-generation path.
    saved = sys.modules.get("numpy")
    present = "numpy" in sys.modules
    sys.modules["numpy"] = None
    prev = r2.UNIVERSAL
    try:
        r2.UNIVERSAL = C
        r2.score_witnesses(data)
    finally:
        r2.UNIVERSAL = prev
        if present:
            sys.modules["numpy"] = saved
        else:
            del sys.modules["numpy"]


def main():
    r1.certify_period()
    exclusion(C, "line", [".011", ".0106", ".0115", ".012"])
    exclusion(F("2.4344808"), "short", [".011", ".0101"])
    exclusion(F("2.434671"), "double", [".037", ".0385", ".036"])
    exclusion(F("2.4345"), "double", [".023"], F(".007"))
    exclusion(F("2.4346"), "double", [".033"], F(".002"))
    exclusion(F("2.4346544"), "double", [".036", ".037"], F(".0005"))
    exclusion(RESTRICTED, "diameter", [".039", ".037", ".04", ".041", ".035"])
    controls()
    print(f"Unrestricted finite ratio > {C}; C_1c <= {1 / C}.", flush=True)


if __name__ == "__main__":
    main()
