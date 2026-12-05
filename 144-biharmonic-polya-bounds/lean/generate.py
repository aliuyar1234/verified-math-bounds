"""Rebuild the planar integer inputs and stage values for the Lean checker."""

from fractions import Fraction
from importlib import import_module
from math import ceil, comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
sys.dont_write_bytecode = True
source = import_module("verify_r2")

DATA = ROOT / "Polya" / "Data"
DATA.mkdir(exist_ok=True)
SCALE = 4 * 10**16


def packed(values):
    return 'ints% "' + " ".join(map(str, values)) + '"'


def arr(items):
    return "#[" + ",".join(items) + "]"


def lelist(items):
    return "[" + ",".join(items) + "]"


def factors(rows):
    return arr(lelist(map(packed, zip(*each))) for each in rows)


def system(blocks):
    slots = [[] for _ in range(180)]
    for block, (_, _, entries) in enumerate(blocks):
        for a, b, v, p, c in entries:
            w = c * 4 * (1 if a == b else 2)
            assert int(w) == w
            slots[5 * (v % 36) + p].append(f"⟨{block},{a},{b},{int(w)}⟩")
    return lelist(map(lelist, slots))


def addtests(init, blocks, fs):
    out = list(init)
    for (_, size, entries), rows in zip(blocks, fs, strict=True):
        assert all(len(rr) == size for rr in rows)
        for i, j, v, p, c in entries:
            w = c * 4 * (1 if i == j else 2)
            assert int(w) == w
            out[5 * (v % 36) + p] += int(w) * sum(rr[i] * rr[j] for rr in rows)
    return out


def header(imp):
    return f"import Polya.{imp}\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace Polya.Dual\n"


def make(key):
    plate = key == 2
    case = "Plate" if plate else "Buck"
    name = case.lower()
    raw = source.unpack(source.CERTIFICATES[2, key])
    labels, blocks, links = (
        source.templates(2) if plate else source.buckling_templates()
    )
    signs = [int(source.positive_label(tag)) for tag in labels]
    hom = [source.homogeneous(b) for b in blocks]
    trans = [
        (
            str(i),
            *(
                source.weighted_transition(2, 2, i)
                if plate
                else source.buckling_transition(2, i)
            ),
        )
        for i in [0, 1]
    ]
    it = iter(raw["fac"])
    fixes = iter(raw["fix"])
    zero = [0] * 180
    start = list(zero)
    start[0] = SCALE
    for wt, words in zip(raw["links"], links, strict=True):
        for j, k, c in words:
            start[5 * j + k] -= 400000000 * wt * c
    globalf = [next(it) for b in trans]
    base = addtests(start, trans, globalf)

    def line(id, typ, value):
        return f"def {name}{id} : {typ} := {value}\n"

    buf = header("Numbers")
    buf += line("Signs", "Array Int", packed(signs))
    buf += line(
        "Links",
        "Array (List (Nat × Nat × Int))",
        arr(lelist(f"({j},{k},{c})" for j, k, c in li) for li in links),
    )
    buf += line("Weights", "Array Int", packed(raw["links"]))
    buf += line("Global", "System", system(trans))
    buf += line("Local", "System", system(blocks))
    buf += line("Hom", "System", system(hom))
    buf += line("Base", "Poly", packed(base))
    buf += line("GlobalFactors", "Factors", factors(globalf))
    buf += f"theorem {name}Base_checked : addTests (addLinks {name}Weights {name}Links) {name}Global {name}GlobalFactors = {name}Base := Array.toList_inj.mp (eq_of_beq (by decide +kernel))\n"
    buf += line(
        "Spec",
        "Spec",
        f"⟨{name}Signs,{name}Links,{name}Global,{name}Local,{name}Hom,{raw['N']},{raw['T']}⟩",
    )
    (DATA / f"{case}System.lean").write_text(buf + "end Polya.Dual\n")
    for tail, N, end in [
        (False, raw["N"], Fraction(raw["R"], 100)),
        (True, raw["T"], Fraction(100, raw["R"])),
    ]:
        step = end / N
        n, d = step.as_integer_ratio()
        pref = case + ("Tail" if tail else "Finite")
        bs = hom if tail else blocks
        normal = (
            base if not tail else [base[5 * (i // 5) + 4 - i % 5] for i in range(180)]
        )
        bname = ("tailBase " + name + "Base") if tail else name + "Base"
        sname = name + ("Hom" if tail else "Local")
        fees = []
        batch = ""
        imports = []
        for idx in range(N + 1):
            fs = [next(it) for b in bs]
            current = addtests(normal, bs, fs)
            if idx == 0:
                prev = current
                prevfs = fs
                continue
            k = idx - 1
            module = f"{pref}{k:03}"
            buf = "namespace " + module + "\n"
            buf += f"def left : Poly := {packed(prev)}\ndef right : Poly := {packed(current)}\n"
            buf += f"def lf : Factors := {factors(prevfs)}\ndef rf : Factors := {factors(fs)}\n"
            for side, f in [("left", "lf"), ("right", "rf")]:
                buf += f"theorem {side}_checked : addTests ({bname}) {sname} {f} = {side} := Array.toList_inj.mp (eq_of_beq (by decide +kernel))\n"
            bounds = []
            constants = []
            cost = Fraction(0)
            eps = Fraction(0)
            for h in range(6):
                adjust = [[] for b in hom]
                for b, rows in next(fixes):
                    assert not adjust[b]
                    adjust[b] = rows
                ad = addtests(zero, hom, adjust)

                def control(i, p):
                    return (
                        sum(
                            comb(i, j) * comb(p, j) * (24 // comb(4, j)) * k ** (p - j)
                            for j in range(min(i, p) + 1)
                        )
                        * n**p
                        * d ** (4 - p)
                    )

                def val(j):
                    return (
                        sum(
                            (
                                (5 - h) * prev[j * 5 + p] * control(min(h, 4), p)
                                + h * current[j * 5 + p] * control(max(h - 1, 0), p)
                            )
                            for p in range(5)
                        )
                        + 120 * d**4 * ad[5 * j]
                    )

                bound = max(
                    0,
                    val(0)
                    + sum(
                        (max(0, val(j)) if signs[j] else abs(val(j)))
                        for j in range(1, 35)
                    ),
                )
                bounds.append(bound)
                buf += f"def correction{h} : Factors := {factors(adjust)}\n"
                buf += f"def adj{h} : Poly := {packed(ad)}\n"
                buf += f"theorem adj{h}_checked : addTests blank {name}Hom correction{h} = adj{h} := Array.toList_inj.mp (eq_of_beq (by decide +kernel))\n"
                buf += f"theorem bound{h}_checked : boundsAt {name}Signs left right adj{h} {n} {d} {k} {h} = {bound} := by decide +kernel\n"
                const = val(35)
                constants.append(const)
                buf += f"theorem const{h}_checked : entryAt left right adj{h} {n} {d} {k} {h} 35 = {const} := by decide +kernel\n"
                denom = 120 * d**4 * SCALE
                if tail:
                    assert const == 0
                    eps = max(eps, Fraction(bound, denom))
                else:
                    area = 2 * step * (k * step / 6 + step * Fraction(h + 1, 42))
                    cap = min(1, (k * step) ** -4) if k else 1
                    cost += area * (bound * cap + const) / denom
            flag = str(tail).lower()
            buf += f"def witness : Cell {name}Spec {name}Base {flag} {k} where\n"
            buf += "  left := ⟨lf, left, left_checked⟩\n  right := ⟨rf, right, right_checked⟩\n"
            buf += (
                "  fix := six "
                + " ".join(f"⟨correction{h}, adj{h}, adj{h}_checked⟩" for h in range(6))
                + "\n"
            )
            buf += "  residual := six " + " ".join(map(str, bounds)) + "\n"
            buf += "  constant := six " + " ".join(f"({v})" for v in constants) + "\n"
            buf += (
                "  checked := six_checks "
                + " ".join(f"⟨bound{h}_checked, const{h}_checked⟩" for h in range(6))
                + "\n"
            )
            fee = ceil((eps if tail else cost) * 10**12)
            fees.append(fee)
            if tail:
                buf += "theorem zero_constant : ∀ h, witness.constant h = 0 := by decide +kernel\n"
                buf += f"theorem price : ∀ h, (witness.residual h:ℚ) ≤ ({fee}/massScale)*den {name}Spec true := by decide +kernel\n"
            else:
                buf += f"theorem price : finiteCost witness ≤ {fee}/massScale := by decide +kernel\n"
            batch += buf + f"end {module}\n"
            if k % 8 == 7 or idx == N:
                batchname = f"{pref}Batch{k // 8:02}"
                # Two chains per chart bound the number of simultaneous compiler processes.
                parent = (
                    ("Data." + imports[-2])
                    if len(imports) >= 2
                    else "Data." + case + "System"
                )
                (DATA / (batchname + ".lean")).write_text(
                    header(parent) + batch + "end Polya.Dual\n"
                )
                imports.append(batchname)
                batch = ""
            prev = current
            prevfs = fs
        (DATA / (pref + "Table.lean")).write_text(
            table(name, case, pref, tail, fees, imports)
        )


def table(name, case, pref, tail, fees, imports):
    flag = str(tail).lower()
    src = (
        "".join(f"import Polya.Data.{i}\n" for i in imports[-2:])
        + "import Polya.WeakDual\n"
    )
    src += "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace Polya.Dual\n"
    num = max(fees) if tail else sum(fees)
    src += f"def {pref}Fees : Array Int := {packed(fees)}\n"
    src += f"def {pref}Value : ℚ := {num}/massScale\n"
    if not tail:
        src += f"def {pref}Fee (k : Fin {len(fees)}) : ℚ := ({pref}Fees[k.val]!:ℚ)/massScale\n"
        src += f"theorem {pref}Sum : ∑ k : Fin {len(fees)}, {pref}Fee k = {pref}Value := by decide +kernel\n"
    src += f"theorem {pref}Entry (P : Primal {name}Spec) (k : Fin {len(fees)}) : baseScore {name}Spec {flag} k (P.X {flag} k) {name}Base ≤ "
    if tail:
        src += f"({pref}Value:ℝ) * ∑ h : Fin 6, P.X true k h 0 := by\n"
    else:
        src += f"({pref}Fee k:ℝ) := by\n"
    src += "  fin_cases k\n"
    for k, fee in enumerate(fees):
        m = f"{pref}{k:03}"
        if tail:
            src += f"  · apply tail_cell_cost P {m}.witness (by decide +kernel) (by decide +kernel) _ {m}.zero_constant\n"
            src += f"    intro h; exact ({m}.price h).trans (mul_le_mul_of_nonneg_right (by decide +kernel) (by decide +kernel))\n"
        else:
            src += f"  · exact (finite_cell_cost P {m}.witness (by decide +kernel) (by decide +kernel)).trans (by exact_mod_cast {m}.price)\n"
    src += "end Polya.Dual\n"
    return src


if __name__ == "__main__":
    for key in [2, 1]:
        make(key)
