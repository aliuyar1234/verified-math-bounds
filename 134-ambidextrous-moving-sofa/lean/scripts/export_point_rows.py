"""Export every active ordinary cell, wall-cap and outer-wall row of the individual grids."""

from pathlib import Path
import gzip
import json
import re
import sys
from export_references import load_source


def read_bank(root):
    bank = {}
    for table in sorted(
        (root / "lean/AmbidextrousSofa/IntegerChecks").glob("Rows*.lean")
    ):
        for cap, coeffs in re.findall(
            r"\(\.leaf \(sparseRow (\(?-?[0-9]+\)?) \[([^\]]*)\]\)\)", table.read_text()
        ):
            keys = tuple(
                (int(j), int(v))
                for j, v in re.findall(r"\(([0-9]+),(-?[0-9]+)\)", coeffs)
            )
            bank[(int(cap.strip("()")), keys)] = len(bank)
    assert len(bank) == 20093
    return bank


def build(root):
    cert = load_source(root)
    bank = read_bank(root)
    raw = json.load(gzip.open(root / "r2_proofs.json.gz", "rt"))
    out = []
    distinct = set()
    for case, events in sorted(raw["partial"].items()):
        m, e = map(int, case.split(","))
        grids = {}
        for ev in events:
            if ev[0] == "split":
                continue
            _, level, n, proof = ev
            if (level, n) not in grids:
                model = cert.Model(m, e, n, cert.PARTIAL_LEVELS[level])
                kinds = [None] * 44
                kinds.extend(f".slice {i}" for i in range(n))
                for j in range(len(model.v)):
                    kinds.extend([f".cap {j} false", f".cap {j} true"])
                    for i in range(n):
                        kinds.extend([f".outer {j} {i} false", f".outer {j} {i} true"])
                grids[level, n] = (model, kinds, set())
            model, kinds, used = grids[level, n]
            for weights in [proof] if ev[0] == "end" else [u[-1] for u in proof]:
                used.update(weights[::2])
        for (level, n), (model, kinds, used) in grids.items():
            for idx in sorted(used):
                if idx >= len(kinds) or not kinds[idx]:
                    continue
                ts, r = model.rows[idx]
                b = bank[r * cert.GRID, tuple(sorted(ts))]
                out.append((b, m, e, level, n, kinds[idx]))
                distinct.add(b)
    print(
        f"{len(out)} context-specific active rows, {len(distinct)} distinct bank rows",
        flush=True,
    )
    return out, len(distinct)


def export(root, folder):
    rows, distinct = build(root)
    folder.mkdir(exist_ok=True, parents=True)
    width = 80
    chunks = [rows[i : i + width] for i in range(0, len(rows), width)]
    bundles = {}
    for k, chunk in enumerate(chunks):
        n = f"Chunk{k:03}"
        out = (
            "import AmbidextrousSofa.PointSource\n\nnamespace AmbidextrousSofa.Radix."
            + n
            + "\n\ndef entries : List SourcePoint := [\n  "
        )
        out += ",\n  ".join(
            f"⟨{b},{m},{e},⟨{level},{cells}⟩,{rule}⟩"
            for b, m, e, level, cells, rule in chunk
        )
        out += (
            "]\n\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\ntheorem valid : entries.all SourcePoint.check=true := by decide +kernel\n\nend AmbidextrousSofa.Radix."
            + n
            + "\n"
        )
        bundle = f"Batch{k // 8:02}"
        bundles.setdefault(bundle, []).append(out.split("\n", 1)[1])
    for name, bodies in bundles.items():
        (folder / f"{name}.lean").write_text(
            "import AmbidextrousSofa.PointSource\n" + "".join(bodies)
        )
    out = "".join(f"import AmbidextrousSofa.PointTables.{name}\n" for name in bundles)
    out += (
        "\nnamespace AmbidextrousSofa.Radix\n\ndef pointGroups : List (List SourcePoint) := ["
        + ", ".join(f"Chunk{k:03}.entries" for k in range(len(chunks)))
        + "]\n\n"
    )
    out += (
        "theorem pointGroups_valid : pointGroups.all (fun r => r.all SourcePoint.check)=true := by\n  simp only [pointGroups,List.all_cons,List.all_nil,Bool.and_eq_true]\n  exact ⟨"
        + ", ".join(f"Chunk{k:03}.valid" for k in range(len(chunks)))
        + ",True.intro⟩\n"
    )
    out += f"theorem pointGroups_count : (pointGroups.map List.length).sum={len(rows)} := by decide +kernel\n"
    out += """
theorem points_from_bodies {S s z} (group : List SourcePoint) (t : SourcePoint) (hg : group ∈ pointGroups) (ht : t ∈ group) (body : CaseBody S s t.middle t.exit z) :
    (IntegerChecks.rows.get t.row).holds (fun i : Fin (columnCount body t.grid) => 100000*column body t.grid i.val) :=
  t.realized body (List.all_eq_true.mp (List.all_eq_true.mp pointGroups_valid _ hg) _ ht)

end AmbidextrousSofa.Radix
"""
    (folder.parent / "PointTables.lean").write_text(out)


if __name__ == "__main__":
    export(Path(sys.argv[1]), Path(sys.argv[2]))
