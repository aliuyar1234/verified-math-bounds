"""Export active rounded rows for one partial root and one core terminal."""

import gzip
import importlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT))
cert = importlib.import_module("r2_cert")


def literal(i):
    return str(i) if i >= 0 else f"({i})"


def terminal_source(namespace, model, rows, dual, scale, value):
    assert value < 0
    out = [
        f"namespace {namespace}",
        "open AmbidextrousSofa.IntegerDual",
        "",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 0",
        "",
        "private def k0 : Key := .root",
    ]
    for i in range(1, len(model.ibounds)):
        d = "left" if i % 2 else "right"
        out.append(f"private def k{i} : Key := .{d} k{(i - 1) // 2}")

    # Low-bit-first keys follow k_(2i+1) = left k_i. Encode the box accordingly.
    def key_of(i):
        if i == 0:
            return ()
        return (i % 2 == 0,) + key_of((i - 1) // 2)

    keyed = {key_of(i): bounds for i, bounds in enumerate(model.ibounds)}

    def key_tree(p=()):
        if p not in keyed and not any(k[: len(p)] == p for k in keyed):
            return ".zero"
        lo, hi = keyed.get(p, (0, 0))
        return f"(.node {literal(lo)} {literal(hi)} {key_tree(p + (False,))} {key_tree(p + (True,))})"

    out += ["", f"def variableBox : Box := {key_tree()}", ""]
    ws = list(zip(dual[::2], dual[1::2]))
    for idx, w in ws:
        ts, rhs = rows[idx]
        ts_text = ", ".join(f"(k{j}, {a})" for j, a in ts)
        out.append(f"private def row{idx} : Row := ⟨[{ts_text}], {rhs}⟩")
    out += [
        "",
        "def weights : Dual := ["
        + ", ".join(f"({w}, row{idx})" for idx, w in ws)
        + "]",
        "",
        f"theorem upper_eq : upper weights variableBox {scale} 0 [] = {value} := by decide",
        "",
        "theorem rows_inconsistent :",
        "    ¬ ∃ x, InBox variableBox x ∧",
        f"      ∀ t ∈ weights, eval x t.2.terms ≤ ({scale} : ℝ) * t.2.rhs := by",
        f"  apply infeasible_of_negative weights variableBox {scale}",
        "  rw [upper_eq]",
        "  decide",
        "",
        f"end {namespace}",
    ]
    return "\n".join(out) + "\n"


def export(name, model, box, dual, scale):
    rows = model.matrix(box)
    value = (
        model.upper(rows, dual, {})
        if isinstance(model, cert.Core)
        else model.upper(rows, dual)
    )
    source = "import AmbidextrousSofa.IntegerDual\n\n" + terminal_source(
        f"AmbidextrousSofa.Pilots.{name}", model, rows, dual, scale, value
    )
    (ROOT / f"lean/AmbidextrousSofa/Pilots/{name}.lean").write_text(source)
    print(name, "variables", len(model.ibounds), "rows", len(dual) // 2, "upper", value)


def main():
    with gzip.open(ROOT / "r2_proofs.json.gz", "rt") as f:
        data = json.load(f)
    (step,) = data["partial"]["1,7"]
    tag, level, n, dual = step
    assert tag == "end"
    m = cert.Model(1, 7, n, cert.PARTIAL_LEVELS[level])
    export("Partial17", m, m.initial(), dual, cert.GRID)
    m = cert.Core(data["skip"], cert.T, data["core_grid"], cert.REFERENCE)
    box = m.initial()
    for ev in data["core"]:
        if ev[0] == "end":
            export("CoreLeftmost", m, box, ev[1], cert.G)
            break
        if ev[0] == "split":
            _, k, cut = ev
            box[k] = box[k][0], cut
            continue
        assert ev[0] == "bound"
        rows = m.matrix(box)
        updated = box.copy()
        for k, sign, b, dual in ev[1]:
            ob = {j: sign * a for j, a in m.forms[k].items()}
            assert m.upper(rows, dual, ob) <= sign * b * cert.A * cert.D
            lo, hi = updated[k]
            updated[k] = (max(b, lo), hi) if sign < 0 else (lo, min(b, hi))
        box = updated


if __name__ == "__main__":
    main()
