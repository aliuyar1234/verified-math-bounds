import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Polya

open Finset
variable {𝕜 I E G : Type*} [RCLike 𝕜] [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- Index the stacked gradient coordinates by pairs (direction, eigenfunction).
The coefficient identity is the gradient pairing with the normalized eigenvector.
Bessel then gives the quadratic form of the inverse-energy compression. -/
theorem gradient_bessel (L : E →ₗᵢ[𝕜] G) (g : I → G) (hg : Orthonormal 𝕜 g)
    (A : E →L[𝕜] EuclideanSpace 𝕜 I) (h : I → ℝ)
    (hc : ∀ w i, ‖A w i‖^2 / h i = ‖inner 𝕜 (g i) (L w)‖^2) (w : E) :
    ∑ i, ‖A w i‖^2 / h i ≤ ‖w‖^2 := by
  simp_rw [hc]
  simpa using hg.sum_inner_products_le (s := Finset.univ) (L w)

/-- Diagonal block domination in quadratic-form order. The proof uses the
weighted scalar Young inequality before summing the coordinates. -/
theorem block_gradient_projection (A : E →L[𝕜] EuclideanSpace 𝕜 I) (h : I → ℝ)
    (hh : ∀ i, 0 < h i)
    (hc : ∀ w, ∑ i, ‖A w i‖^2 / h i ≤ ‖w‖^2) (y : EuclideanSpace 𝕜 I) :
    ‖A.adjoint y‖^2 ≤ ∑ i, h i * ‖y i‖^2 := by
  let w := A.adjoint y
  have he : ‖w‖^2 = ∑ i, RCLike.re (inner 𝕜 (A w i) (y i)) := by
    calc
      _ = RCLike.re (inner 𝕜 w (A.adjoint y)) := norm_sq_eq_re_inner w
      _ = _ := by rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, map_sum]
  have hi (i : I) : 2 * RCLike.re (inner 𝕜 (A w i) (y i)) ≤
      ‖A w i‖^2 / h i + h i * ‖y i‖^2 := by
    have hu : 2 * (‖A w i‖ * ‖y i‖) - h i * ‖y i‖^2 ≤ ‖A w i‖^2 / h i := by
      rw [le_div_iff₀ (hh i)]
      nlinarith [sq_nonneg (‖A w i‖ - h i * ‖y i‖)]
    linarith [re_inner_le_norm (𝕜 := 𝕜) (A w i) (y i)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum, ← he, Finset.sum_add_distrib] at hs
  change ‖w‖^2 ≤ _
  linarith [hc w]

/-- For the column of Hermitian momenta, the adjoint-column product is B.
Consequently the left side is the quadratic form of B squared. -/
theorem gradient_B_squared (A : E →L[𝕜] EuclideanSpace 𝕜 I) (h : I → ℝ)
    (hh : ∀ i, 0 < h i)
    (hc : ∀ w, ∑ i, ‖A w i‖^2 / h i ≤ ‖w‖^2) (w : E) :
    ‖A.adjoint (A w)‖^2 ≤ ∑ i, h i * ‖A w i‖^2 :=
  block_gradient_projection A h hh hc (A w)

end Polya
