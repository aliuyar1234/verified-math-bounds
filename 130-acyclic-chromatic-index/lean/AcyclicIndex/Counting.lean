import AcyclicIndex.Bounds
import Mathlib.Data.Finset.Card

namespace AcyclicIndex.Codegree
open Finset
variable {E : Type*} [DecidableEq E]

theorem iterated_deletion (Z : Finset E → ℝ) {β : ℝ} (hb : 0 ≤ β)
    (S T : Finset E) (sub : T ⊆ S)
    (step : ∀ U ⊆ S, ∀ e ∈ U, β * Z (U.erase e) ≤ Z U) :
    β^(S.card-T.card)* Z T ≤ Z S := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    by_cases h : T = S
    · simp [h]
    obtain ⟨e,he,hT⟩ := ssubset_iff_exists_subset_erase.mp (ssubset_of_subset_of_ne sub h)
    have hcard := card_erase_add_one he
    have hle := card_le_card hT
    have hpow : S.card-T.card = (S.erase e).card-T.card+1 := by omega
    rw [hpow,pow_succ,mul_comm (β^_),mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (ih (S.erase e) (erase_ssubset he) hT (fun U hU => step U (hU.trans (erase_subset ..)))) hb).trans
      (step S (Subset.rfl) e he)

theorem cycle_series {b : ℝ} (hb : 1 < b) (N : Nat) :
    ∑ j ∈ range N, (1/b)^(2*j+3) ≤ 1/(b*(b^2-1)) := by
  have hb0 : b ≠ 0 := by linarith
  have hs : b^2-1 ≠ 0 := by nlinarith
  have hpos : 0 < b*(b^2-1) := mul_pos (by linarith) (by nlinarith)
  have heq : ∀ n : Nat, ∑ j ∈ range n, (1/b)^(2*j+3) =
      (1-(1/b)^(2*n))/(b*(b^2-1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, show 2*(n+1)=2*n+2 by omega, pow_add, pow_add]
      field_simp [hb0,hs]
      ring
  rw [heq]
  apply div_le_div_of_nonneg_right _ hpos.le
  have : 0 ≤ (1/b)^(2*N) := by positivity
  linarith

end AcyclicIndex.Codegree
