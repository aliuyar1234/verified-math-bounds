import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! A trace bound for a subspace, with the rows above a threshold removed by exact orthogonality. -/

namespace SpencerDiscrepancy

open Finset Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {I : Type*} [Fintype I]

/-- At least one basis vector has at most the allowed average quadratic cost. -/
theorem trace_direction (W : Submodule ℝ E) (v : I → E) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) {k budget : ℝ} (hv : ∀ i, ‖v i‖ ^ 2 ≤ k)
    (hd : 0 < finrank ℝ W) (hb : (∑ i, w i)*k ≤ (finrank ℝ W : ℝ)*budget) :
    ∃ u : W, ‖u‖ = 1 ∧ ∑ i, w i * ⟪v i, (u : E)⟫ ^ 2 ≤ budget := by
  classical
  let b := stdOrthonormalBasis ℝ W
  let : Nonempty (Fin (finrank ℝ W)) := ⟨⟨0, hd⟩⟩
  have hon := b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have hrow (i) : ∑ j, ⟪v i, (b j : E)⟫ ^ 2 ≤ k := by
    have h := hon.sum_inner_products_le (s := univ) (v i)
    simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs] at h
    change ∑ j, ⟪(b j : E), v i⟫ ^ 2 ≤ ‖v i‖ ^ 2 at h
    calc _ = ∑ j, ⟪(b j : E), v i⟫ ^ 2 := sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
         _ ≤ _ := h.trans (hv i)
  have hsum : ∑ j, ∑ i, w i * ⟪v i, (b j : E)⟫ ^ 2 ≤ ∑ _ : Fin (finrank ℝ W), budget := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    calc _ ≤ ∑ i, w i * k := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i) (hw i)
         _ ≤ _ := by simpa [sum_mul] using hb
  obtain ⟨j, _, hj⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨b j, b.orthonormal.norm_eq_one j, hj⟩

/-- The capped sum pays for the trace after imposing all heavy-row constraints. -/
theorem capped_direction (W : Submodule ℝ E) (v : I → E) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) {k ρ : ℝ} (hk : 0 ≤ k) (hρ : 0 ≤ ρ)
    (hv : ∀ i, ‖v i‖ ^ 2 ≤ k)
    (hcount : (univ.filter fun i ↦ ρ < w i).card < finrank ℝ W)
    (hcap : ∑ i, min (w i) ρ ≤ (finrank ℝ W : ℝ)*ρ) :
    ∃ u : W, ‖u‖ = 1 ∧ (∀ i, ρ < w i → ⟪v i, (u : E)⟫ = 0) ∧
      ∑ i, w i * ⟪v i, (u : E)⟫ ^ 2 ≤ k*ρ := by
  classical
  let H := univ.filter (fun i ↦ ρ < w i)
  let T : W →ₗ[ℝ] (H → ℝ) :=
    LinearMap.pi fun i ↦ (innerₛₗ ℝ (v i)).comp W.subtype
  let K := LinearMap.ker T
  have hdim : finrank ℝ W ≤ H.card + finrank ℝ K := by
    have he := T.finrank_range_add_finrank_ker
    have hr := T.range.finrank_le
    have ht : finrank ℝ (H → ℝ) = H.card := by simp
    change finrank ℝ W ≤ H.card + finrank ℝ T.ker
    omega
  have hpos : 0 < finrank ℝ K := by change H.card < finrank ℝ W at hcount; omega
  let light (i : I) := if i ∈ H then 0 else w i
  have hl i : 0 ≤ light i := by dsimp [light]; split <;> simp [hw]
  have hsplit (i) : min (w i) ρ = light i + (if i ∈ H then ρ else 0) := by
    by_cases h : ρ < w i <;> simp [light, H, h, le_of_lt, le_of_not_gt]
  have hweight : (∑ i, light i) + (H.card : ℝ)*ρ ≤ (finrank ℝ W : ℝ)*ρ := by
    simpa [hsplit, sum_add_distrib] using hcap
  have hdim' : (finrank ℝ W : ℝ) ≤ H.card + (finrank ℝ K : ℝ) := by exact_mod_cast hdim
  have hmass : ∑ i, light i ≤ (finrank ℝ K : ℝ)*ρ := by
    nlinarith [mul_le_mul_of_nonneg_right hdim' hρ]
  let project (i : I) : W := W.orthogonalProjectionOnto (v i)
  have hv' i : ‖project i‖ ^ 2 ≤ k := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (W.norm_orthogonalProjectionOnto_apply_le _) 2).trans (hv i)
  obtain ⟨u, hunit, hcost⟩ := trace_direction K project light hl hv' hpos (budget := k*ρ)
    (by nlinarith [mul_le_mul_of_nonneg_right hmass hk])
  have hortho (i) (hi : ρ < w i) : ⟪v i, ((u : W) : E)⟫ = 0 := by
    have hiH : i ∈ H := by simpa [H] using hi
    have he : T (u : W) = 0 := u.property
    exact congrFun he (⟨i, hiH⟩ : H)
  refine ⟨u.val, hunit, hortho, ?_⟩
  calc _ = ∑ i, light i * ⟪project i, (u : W)⟫ ^ 2 := by
         apply sum_congr rfl
         intro i _
         by_cases h : ρ < w i
         · simp [light, H, h, hortho i h]
         · simp [light, H, h, project]
       _ ≤ _ := hcost

end SpencerDiscrepancy
