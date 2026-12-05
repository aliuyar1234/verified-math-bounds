import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Polya

open Finset MeasureTheory
variable {I G : Type*} [Fintype I] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The residual plane wave is u and the residual gradient columns are g.
Realification allows the same bound for the real parts of complex pairings. -/
theorem vector_gram_cap (ξ c : EuclideanSpace ℝ I) (u : G) (g : I → G)
    {f E v : ℝ} (hf : 0 ≤ f)
    (hu : ‖u‖^2 = 1-f) (hg : ∑ i, ‖g i‖^2 = E-v)
    (hc : ∀ i, inner ℝ u (g i) = Real.sqrt f * (ξ i-c i)) :
    f * ‖ξ-c‖^2 ≤ (1-f)*(E-v) := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← hu, ← hg, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have cs := real_inner_mul_inner_self_le u (g i)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hc] at cs
  change f * (ξ i - c i)^2 ≤ _
  nlinarith [Real.sq_sqrt hf, congrArg (fun z : ℝ => z * (ξ i - c i)^2) (Real.sq_sqrt hf)]

/-- The exceptional value is one when both the residual energy and radial
displacement vanish. -/
def cap (e s : ℝ) : ℝ := if e + s^2 = 0 then 1 else e/(e+s^2)

theorem radial_gram_cap {f e r p : ℝ} (hf : f ≤ 1) (he : 0 ≤ e)
    (h : f*(r-p)^2 ≤ (1-f)*e) : f ≤ cap e (r-p) := by
  unfold cap
  split_ifs with hz
  · exact hf
  · apply (le_div_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr
    linarith

theorem vector_radial_cap {ξ c θ : EuclideanSpace ℝ I} {f E v : ℝ}
    (hθ : ‖θ‖ = 1) (hf : 0 ≤ f) (hf1 : f ≤ 1) (he : v ≤ E)
    (h : f*‖ξ-c‖^2 ≤ (1-f)*(E-v)) :
    f ≤ cap (E-v) (inner ℝ θ ξ - inner ℝ θ c) := by
  apply radial_gram_cap hf1 (sub_nonneg.mpr he)
  rw [← inner_sub_right]
  have hcs := real_inner_mul_inner_self_le θ (ξ-c)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hθ] at hcs
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ hf
  nlinarith

/-- Scalar quadratic majorant of the Gram cap, including zero denominator. -/
theorem gram_tangent {f e s : ℝ} (hf : f ≤ 1) (he : 0 ≤ e)
    (hc : f*s^2 ≤ (1-f)*e) (y : ℝ) :
    f ≤ 1 - 2*y*s + y^2*(e+s^2) := by
  by_cases hz : e+s^2 = 0
  · have hs : s = 0 := by nlinarith [sq_nonneg s]
    have he0 : e = 0 := by simpa [hs] using hz
    simpa [hs,he0] using hf
  · have hpos : 0 < e+s^2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
    apply le_of_mul_le_mul_right (a := e+s^2) _ hpos
    nlinarith [sq_nonneg (y*(e+s^2)-s)]

end Polya
