module

public import FEI.GapTable
public import FEI.CapCheck
public import FEI.SlopeCheck
public import FEI.JumpCheck

/-! Every tabulated bound is validated by natural-number arithmetic. -/
@[expose] public section
noncomputable section
namespace FEI.Gap

def cellsOK : ℕ → List Cell → Bool
  | d, [] => d == 1024
  | d, r :: rs => capCheck d r.ceiling &&
      Nat.ble 1000000000 (r.intercept * 2^d) &&
      slopeCheck d r.slope && jumpCheck d r.jump && cellsOK (d+1) rs

theorem cells_sound {d : ℕ} {rs : List Cell} (h : cellsOK d rs = true) : ValidFrom d rs := by
  induction rs generalizing d with
  | nil => simpa [ValidFrom,cellsOK] using h
  | cons r rs ih =>
    simp only [cellsOK,Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨hc,hi⟩,hs⟩,hj⟩,ht⟩ := h
    rw [ValidFrom]
    refine ⟨⟨capCheck_sound hc,?_,slopeCheck_sound hs,jumpCheck_sound hj⟩,ih ht⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem table_valid : ValidFrom 1 table := by
  apply cells_sound
  decide +kernel

theorem last_cap : cap 1023 ≤ 1/40 := by
  have h := capCheck_sound (d := 1023) (m := 25000000) (by decide +kernel)
  exact h.trans (by norm_num)

end FEI.Gap
