import SpencerDiscrepancy.ProfileFunction

/-! Indexed evaluation of the glued profile inside any certified quadratic cell. -/

namespace SpencerDiscrepancy.Profile

open Cells

deriving instance DecidableEq for Step

def lookup (k : Knot) (steps : List Step) (i : ℕ) : Option (Knot × Step) :=
  match steps,i with
  | [],_ => none
  | c::_,0 => some (k,c)
  | c::cs,i+1 => lookup c.stop cs i

theorem mem_of_lookup {k start : Knot} {step : Step} {cs : List Step} {i : ℕ}
    (h : lookup start cs i = some (k,step)) : InCell k step start cs := by
  induction cs generalizing start i with
  | nil => simp [lookup] at h
  | cons c cs ih =>
    cases i with
    | zero =>
      simp [lookup] at h
      obtain ⟨rfl,rfl⟩ := h
      exact .here _
    | succ i => exact .later _ _ (ih h)

theorem InCell.append_left {k start : Knot} {step : Step} {cs tail : List Step}
    (h : InCell k step start cs) : InCell k step start (cs ++ tail) := by
  induction h with
  | here => exact .here _
  | later _ _ _ ih => exact .later _ _ ih

theorem InCell.append_right {p : Parameters} {k start stop : Knot} {step : Step}
    {cs tail : List Step} (hc : Chain p start stop cs) (h : InCell k step stop tail) :
    InCell k step start (cs ++ tail) := by
  induction hc with
  | nil => exact h
  | cons _ _ ih => exact .later _ _ (ih h)

private theorem start_le {p : Data} (hp : Valid p) {k start last : Knot} {c : Step} {cs : List Step}
    (hm : InCell k c start cs) (hc : Chain p.params start last cs) : coord p start ≤ coord p k := by
  induction hm with
  | here => rfl
  | later _ _ _ ih => cases hc with | cons h ht => exact (joins hp h).1.le.trans (ih ht)

theorem at_cell {p : Data} (hp : Valid p) {k : Knot} {c : Step} (hm : InCell k c p.start p.steps)
    {z : ℝ} (hl : coord p k < z) (hr : z ≤ coord p c.stop) :
    regularizer p z = cellValue p k c z ∧ derivative p z = cellSlope p k c z := by
  have ha : a p < z := (start_le hp hm hp.cells).trans_lt hl
  have aux {start last cs} (hc : Chain p.params start last cs) (h : InCell k c start cs) :
      right p start cs z = cellValue p k c z ∧ rightSlope p start cs z = cellSlope p k c z := by
    induction h with
    | here => simp [right,rightSlope,hr]
    | later _ c _ ih =>
      cases hc with | cons _ ht =>
        have hb := (start_le hp ‹InCell _ _ _ _› ht).trans_lt hl
        simpa [right,rightSlope,hb.not_ge] using ih ht
  simpa [regularizer,derivative,ha.not_ge] using aux hp.cells hm

end SpencerDiscrepancy.Profile
