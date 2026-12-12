module

public import FEI.Ladder

/-! Integer certificates for the binomial slopes in the gap inequality.
One pass maintains the current binomial coefficient and its strict prefix
sum. Reflection of ranks reduces the calculation to the lower half. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset

def slopeLoop (d k : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, j, c, s =>
    Nat.ble (c * (c-1) * 1000000000) (k * s) &&
      slopeLoop d k n (j+1) (c * (d-j) / (j+1)) (s+c)

def slopeCheck (d a : ℕ) : Bool := slopeLoop d (a * 2^d) (d/2+1) 0 1 0

private theorem slopeLoop_sound {d k n j : ℕ}
    (h : slopeLoop d k n j (d.choose j) (∑ i ∈ range j, d.choose i) = true)
    (r : ℕ) (hl : j ≤ r) (hu : r < j+n) :
    d.choose r * (d.choose r - 1) * 1000000000 ≤ k * ∑ i ∈ range r, d.choose i := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [slopeLoop,Bool.and_eq_true,Nat.ble_eq] at h
    rcases h with ⟨hc,hs⟩
    rcases hl.eq_or_lt with he|he
    · exact he ▸ hc
    rw [← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos j),
      ← sum_range_succ] at hs
    exact ih hs he (by omega)

theorem slopeCheck_sound {d a : ℕ} (h : slopeCheck d a = true) :
    SlopeOK d ((a:ℝ)/1000000000) := by
  refine ⟨by positivity,?_⟩
  have he : slopeLoop d (a * 2^d) (d/2+1) 0 (d.choose 0) (∑ i ∈ range 0, d.choose i) =
      true := by rw [range_zero,sum_empty,Nat.choose_zero_right]; exact h
  have hb (j : ℕ) (hj : j ≤ d/2) :
      (d.choose j:ℝ) * ((d.choose j:ℝ)-1) ≤
        (a:ℝ)/1000000000 * 2^d * ∑ i ∈ range j, (d.choose i:ℝ) := by
    have hc := slopeLoop_sound he j (Nat.zero_le _) (by omega)
    have hp : 1 ≤ d.choose j := Nat.choose_pos (by omega)
    have hs := Nat.cast_le (α := ℝ) |>.mpr hc
    push_cast [Nat.cast_sub hp] at hs
    linarith only [hs]
  intro j hj
  rcases le_or_gt j (d/2) with h₁|h₁
  · exact hb _ h₁
  have h₂ := hb (d-j) (by omega)
  rw [Nat.choose_symm hj] at h₂
  apply h₂.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity

end FEI
