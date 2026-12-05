"""Translate R2's event stream into a branching proof over checked record indices."""

from pathlib import Path
import gzip
import json
import sys


def write(input_path, folder):
    with gzip.open(input_path, "rt") as stream:
        raw = json.load(stream)
    folder.mkdir(parents=True, exist_ok=True)
    pointer = 0
    roots = []
    groups = {}
    for case, tree in [*sorted(raw["partial"].items()), ("core", raw["core"])]:
        if case == "core":
            region = 64
        else:
            m, e = map(int, case.split(","))
            region = 8 * m + e
        start = pointer
        steps = iter(tree)
        defs = []
        leaves = 0

        def visit():
            nonlocal pointer, leaves
            ev = next(steps)
            if ev[0] == "split":
                if region == 64:
                    key, b = ev[1:]
                else:
                    side, k, b = ev[1:]
                    key = 48 * side + k
                a = visit()
                d = visit()
                expr = f".split {key} ({b}) {a} {d}"
            else:
                if region == 64:
                    grid = "⟨2,18⟩"
                else:
                    grid = f"⟨{ev[1]},{ev[2]}⟩"
                if ev[0] == "end":
                    expr = f".terminal {grid} (audited {pointer})"
                    leaves += 1
                    pointer += 1
                elif ev[0] == "bound":
                    lo = pointer
                    n = len(ev[-1])
                    pointer += n
                    child = visit()
                    expr = f".contract (block {grid} {lo} {n} (by decide)) {child}"
                else:
                    raise ValueError(ev[0])
            label = f"node{len(defs)}"
            defs.append(f"private def {label} : Branches rows := {expr}")
            return label

        root = visit()
        assert next(steps, None) is None
        name = f"Case{region:02}"
        roots.append((region, name, start, pointer, leaves))
        out = (
            "import AmbidextrousSofa.Registry\n\nnamespace AmbidextrousSofa.IntegerChecks."
            + name
            + "\nopen Radix\n\n"
        )
        out += "\n".join(defs)
        out += f"\n\ndef tree : Branches rows := {root}\n\nset_option maxRecDepth 16384\nset_option maxHeartbeats 0\n"
        out += (
            f"theorem serials : tree.scan {start}=some {pointer} := by decide +kernel\n"
        )
        out += f"theorem size : tree.size=({leaves},{pointer - start}) := by decide +kernel\n"
        out += f"\nend AmbidextrousSofa.IntegerChecks.{name}\n"
        group = f"Batch{(len(roots) - 1) // 10}"
        groups.setdefault(group, []).append(out.split("\n", 1)[1])
    assert pointer == 9266
    for name, bodies in groups.items():
        (folder / f"{name}.lean").write_text(
            "import AmbidextrousSofa.Registry\n" + "".join(bodies)
        )
    out = "".join(f"import AmbidextrousSofa.Branches.{name}\n" for name in groups)
    out += "\nnamespace AmbidextrousSofa.IntegerChecks\nopen Radix\n\n"
    out += (
        "def roots : List (Nat × Branches rows) := ["
        + ", ".join(f"({n},{name}.tree)" for n, name, *_ in roots)
        + "]\n"
    )
    out += "\ntheorem regions : roots.map Prod.fst=((List.range 64).filter (fun k => max (k/8) (k%8) ≥ 2))++[64] := by decide +kernel\n"
    out += "theorem treeCount : roots.length=61 := rfl\n"
    out += "set_option maxRecDepth 32768\nset_option maxHeartbeats 0\n"
    out += "theorem leafCount : (roots.map (fun p => p.2.size.1)).sum=110 := by decide +kernel\n"
    out += "theorem orderedRecords : roots.foldlM (fun k p => p.2.scan k) 0=some 9266 := by decide +kernel\n"
    out += "\ntheorem roots_inconsistent (r : Nat) (t : Branches rows) (_ : (r,t) ∈ roots) (v : Nat → ℝ) : ¬t.realized v := t.inconsistent v\n\nend AmbidextrousSofa.IntegerChecks\n"
    (folder.parent / "Branches.lean").write_text(out)


if __name__ == "__main__":
    write(Path(sys.argv[1]), Path(sys.argv[2]))
