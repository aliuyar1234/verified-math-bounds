"""Find the ordinary area rows in the exported shared row tables."""

from fractions import Fraction
from pathlib import Path
import re
import sys
from export_references import load_source


def write(root, output):
    cert = load_source(root)
    candidates = {}
    for n in (24, 40):
        for k in range(19, 63):
            v = Fraction(k, 100)
            terms, rhs = cert.integer_row(
                {
                    0: 2 * cert.PARTIAL_T * v - 1,
                    **{j: Fraction(1, n) for j in range(1, 1 + 2 * n)},
                },
                cert.PARTIAL_T * v * v,
            )
            candidates[rhs * cert.GRID, terms] = (n, k)
    found = []
    total = 0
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
            test = candidates.get((int(cap.strip("()")), keys))
            if test:
                found.append((total, *test))
            total += 1
    assert (total, len(found)) == (20093, 45)
    out = (
        """import AmbidextrousSofa.AreaMatrix
import AmbidextrousSofa.Columns

namespace AmbidextrousSofa.Radix
open Slices Set MeasureTheory

structure AreaIndex where
  row : Nat
  cells : Nat
  hundredths : Nat
deriving Inhabited

def activeAreaRows : Array AreaIndex := #[
  """
        + ",\n  ".join(f"⟨{i},{n},{k}⟩" for i, n, k in found)
        + """]

def verifiedAreaIndex (i : Fin 45) : AreaIndex := activeAreaRows[i.val]!

def AreaIndex.generated (t : AreaIndex) : Row :=
  let v : ℚ := t.hundredths/100
  roundedRow 100000 1000000000 true (areaTerms t.cells (16499/10000) v) ((16499/10000)*v^2)

def Row.agrees (a b : Row) : Bool := a.code==b.code && a.cap==b.cap && a.rhs==b.rhs
theorem Row.eq_of_agrees {a b : Row} (h : a.agrees b=true) : a=b := by
  obtain ⟨⟨hc,hm⟩,hr⟩ := by simpa only [Row.agrees,Bool.and_eq_true,beq_iff_eq] using h
  cases a;cases b;congr

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem areas_match : ∀ i : Fin 45, 0<(verifiedAreaIndex i).cells ∧
    (IntegerChecks.rows.get (verifiedAreaIndex i).row).agrees (verifiedAreaIndex i).generated=true := by decide +kernel

/-- Each of the 45 active ordinary slice rows on the 24-cell and 40-cell
meshes holds for the actual measurements of every normalized sofa. -/
theorem active_area_rows_hold {S s m e z} (b : CaseBody S s m e z) (compact : IsCompact S)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) (i : Fin 45) (level : Nat) :
    let a := verifiedAreaIndex i
    let grid : Grid := ⟨level,a.cells⟩
    let d := 1+2*a.cells+2*(meshAngles grid m e).length+(endColumns b).length
    (IntegerChecks.rows.get a.row).holds (fun j : Fin d => 100000*column b grid j.val) := by
  obtain ⟨hn,hrow⟩ := areas_match i
  dsimp only
  rw [Row.eq_of_agrees hrow]
  let a := verifiedAreaIndex i
  let g : Grid := ⟨level,a.cells⟩
  let d := 1+2*a.cells+2*(meshAngles g m e).length+(endColumns b).length
  have hd : 2*a.cells<d := by dsimp [d];omega
  apply roundedRow_holds 100000 1000000000 true _ _ (column b g) (column_lower b g) (areaTerms_indices hd _ _)
  apply areaTerms_eval (finitePoseBody b.toFinitePoses) _ hn _ _ (by norm_num) _ _ (column_zero b g)
    (column_low b g) (column_high b g)
  have he := FinitePoses.scaled_lower b.toFinitePoses compact (by norm_num [screeningThreshold]) large
  simpa [screeningThreshold] using he

end AmbidextrousSofa.Radix
"""
    )
    output.write_text(out)


if __name__ == "__main__":
    write(Path(sys.argv[1]), Path(sys.argv[2]))
