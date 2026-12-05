import Bloch.CenterData
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

open Set Metric

namespace Bloch.Centers

noncomputable def toComplex (p : Point) : ℂ :=
  ⟨(p.1 : ℝ) / 10000000, (p.2 : ℝ) / 10000000⟩

theorem mem_halfDisk {row : List Point} (hr : row ∈ rows) {p : Point} (hp : p ∈ row) :
    toComplex p ∈ ball (0 : ℂ) (1/2) := by
  have hrow := List.all_eq_true.mp all_valid row hr
  have hpoint := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hrow).2 p hp
  have hi : p.1 * p.1 + p.2 * p.2 ≤ (736423132770 : ℤ) := of_decide_eq_true hpoint
  have hR : (p.1 : ℝ) * p.1 + (p.2 : ℝ) * p.2 ≤ 736423132770 := by exact_mod_cast hi
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
    Complex.sq_norm, Complex.normSq_apply]
  dsimp [toComplex]
  linarith

/-- All convex combinations of the eight actual centers of a leaf stay in the disk. -/
theorem centerCombination_mem {row : List Point} (hr : row ∈ rows)
    {p : Fin 8 → Point} (hp : ∀ i, p i ∈ row)
    {w : Fin 8 → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∑ i, w i • toComplex (p i) ∈ ball (0 : ℂ) (1/2) :=
  (convex_ball (0 : ℂ) (1/2)).sum_mem (fun i _ => hw i) hs
    (fun i _ => mem_halfDisk hr (hp i))

end Bloch.Centers
