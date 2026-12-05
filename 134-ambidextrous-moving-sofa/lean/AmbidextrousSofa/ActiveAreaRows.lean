import AmbidextrousSofa.AreaMatrix
import AmbidextrousSofa.Columns

namespace AmbidextrousSofa.Radix
open Slices Set MeasureTheory

structure AreaIndex where
  row : Nat
  cells : Nat
  hundredths : Nat
deriving Inhabited

def activeAreaRows : Array AreaIndex := #[
  ⟨0,24,53⟩,
  ⟨41,24,20⟩,
  ⟨99,24,50⟩,
  ⟨142,24,48⟩,
  ⟨174,24,46⟩,
  ⟨193,24,45⟩,
  ⟨206,24,38⟩,
  ⟨237,24,43⟩,
  ⟨252,24,41⟩,
  ⟨277,24,42⟩,
  ⟨297,24,40⟩,
  ⟨331,24,44⟩,
  ⟨344,24,39⟩,
  ⟨375,24,36⟩,
  ⟨400,24,31⟩,
  ⟨401,24,32⟩,
  ⟨417,24,47⟩,
  ⟨430,24,27⟩,
  ⟨456,24,25⟩,
  ⟨477,24,23⟩,
  ⟨478,24,24⟩,
  ⟨487,24,51⟩,
  ⟨557,24,28⟩,
  ⟨850,24,49⟩,
  ⟨917,24,29⟩,
  ⟨918,24,30⟩,
  ⟨944,24,33⟩,
  ⟨967,24,35⟩,
  ⟨1035,24,37⟩,
  ⟨1046,24,34⟩,
  ⟨1101,24,26⟩,
  ⟨1580,40,45⟩,
  ⟨1678,40,35⟩,
  ⟨1737,40,44⟩,
  ⟨1791,40,36⟩,
  ⟨1811,40,43⟩,
  ⟨1840,40,37⟩,
  ⟨1898,40,42⟩,
  ⟨1908,40,38⟩,
  ⟨1953,40,39⟩,
  ⟨1978,40,41⟩,
  ⟨2023,40,40⟩,
  ⟨2617,24,21⟩,
  ⟨3269,24,52⟩,
  ⟨3315,24,22⟩]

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
