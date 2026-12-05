"""Extract the signed corner coordinates. Lean checks the bounds on the literals."""

import runpy
import sys
from pathlib import Path

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
verifier = runpy.run_path(str(here.parent / "verify_r2.py"))
_, tree, _ = verifier["decode_certificate"]()
rows = sorted((n[0], n[1]) for n in tree["nodes"] if isinstance(n, list) and len(n) == 2)
assert [i for i, _ in rows] == list(range(444))
text = ["""namespace Bloch.Centers

abbrev Point := Int × Int

def squaredRadius (p : Point) : Int := p.1 * p.1 + p.2 * p.2

def validRow (row : List Point) : Bool :=
  row.length == 8 && row.all (fun p => decide (squaredRadius p ≤ 736423132770))
"""]
blocks = []
for start in range(0, len(rows), 16):
    name = f"block{start // 16}"
    blocks.append(name)
    lines = []
    for _, row in rows[start : start + 16]:
        assert len(row) == 8
        lines.append("    [" + ", ".join(f"({x}, {y})" for x, y in row) + "]")
    text.append(f"private def {name} : List (List Point) := [\n" + ",\n".join(lines) + "]\n")
    text.append(f"private theorem {name}_valid : {name}.all validRow = true := by decide\n")
text.append("def rows : List (List Point) :=\n  " + " ++\n  ".join(blocks) + "\n")
text.append("set_option maxRecDepth 8192 in\ntheorem length_rows : rows.length = 444 := by decide\n")
text.append("theorem all_valid : rows.all validRow = true := by\n  simp only [rows, List.all_append,\n    "
            + ", ".join(k + "_valid" for k in blocks) + ", Bool.and_self]\n")
text.append("end Bloch.Centers\n")
(here / "Bloch" / "CenterData.lean").write_text("\n".join(text))
