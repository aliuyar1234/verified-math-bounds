import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Dobrowolski

open Finset
open scoped RealInnerProductSpace

/-- Blichfeldt's pointwise bound on a finite set of displacements. Integrating
this weight is the volume step of the elementary packing argument. -/
theorem blichfeldt_weight_sum {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (v : ι → E) {D : ℝ} (hD : 0 < D)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → D ≤ ‖v i - v j‖) :
    ∑ i ∈ s, max 0 (1 - 2*‖v i‖^2/D^2) ≤ 1 := by
  classical
  let w := fun i => 1 - 2*‖v i‖^2/D^2
  let t := s.filter (fun i => 0 ≤ w i)
  have heq : ∑ i ∈ s, max 0 (w i) = ∑ i ∈ t, w i := by
    rw [show t = s.filter (fun i => 0 ≤ w i) from rfl, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : 0 ≤ w i <;> simp [h, max_def]
  change ∑ i ∈ s, max 0 (w i) ≤ 1
  rw [heq]
  by_cases ht : t = ∅
  · simp [ht]
  have hc : 0 < (t.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
  let A := ∑ i ∈ t, ‖v i‖^2
  have pairBound (i : ι) (hi : i ∈ t) :
      (t.card:ℝ)*D^2-D^2 ≤ ∑ j ∈ t, ‖v i-v j‖^2 := by
    calc _ = ∑ j ∈ t, (D^2 - if j=i then D^2 else 0) := by simp [sum_sub_distrib, hi]
         _ ≤ _ := by
           apply sum_le_sum
           intro j hj
           by_cases hji : j = i
           · simp [hji]
           · simp only [hji, ite_false, sub_zero]
             exact pow_le_pow_left₀ hD.le
               (hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (Ne.symm hji)) 2
  have hsum := sum_le_sum pairBound
  have henergy : ∑ i ∈ t, ∑ j ∈ t, ‖v i - v j‖^2 =
      2*t.card*A - 2*‖∑ i ∈ t, v i‖^2 := by
    simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq, A]
    ring
  rw [henergy] at hsum
  simp only [sum_const, nsmul_eq_mul] at hsum
  have hh : (t.card : ℝ) * (t.card * D^2-D^2) ≤ t.card * (2*A) := by
    linarith only [hsum, sq_nonneg ‖∑ i ∈ t, v i‖]
  have hsingle := (le_of_mul_le_mul_left hh hc)
  change ∑ i ∈ t, (1-2*‖v i‖^2/D^2) ≤ 1
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div, ← mul_sum]
  change (t.card : ℝ) - 2*A/D^2 ≤ 1
  have hD2 : 0 < D^2 := by positivity
  linarith only [(le_div_iff₀ hD2).2 (show ((t.card:ℝ)-1)*D^2 ≤ 2*A by linarith only [hsingle])]

end Dobrowolski
