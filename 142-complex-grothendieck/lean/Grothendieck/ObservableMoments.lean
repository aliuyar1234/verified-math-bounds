import Grothendieck.MehlerDensity

open MeasureTheory Complex
open scoped ComplexConjugate

namespace Grothendieck

private def regroup {α : Type*} (p : (α × α) × (α × α)) :=
  ((p.1.1,p.2.1),(p.1.2,p.2.2))

private theorem regroup_preserving {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] :
    MeasurePreserving regroup ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)) := by
  let L := measurePreserving_prodAssoc μ μ (μ.prod μ)
  let A := measurePreserving_prodAssoc μ μ μ
  have swap : MeasurePreserving (Prod.swap : α × α → α × α) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have mid := A.comp ((swap.prod (MeasurePreserving.id μ)).comp A.symm)
  exact L.symm.comp (((MeasurePreserving.id μ).prod mid).comp L)

noncomputable def observations (p : Vectors 2 × Vectors 2) : (ℂ × ℂ) × (ℂ × ℂ) :=
  ((p.1 0,p.2 0),(p.1 1,p.2 1))

@[fun_prop] theorem observations_measurable : Measurable observations := by unfold observations; fun_prop

/-- At covariance zero, group the four observations by the side of the rounding rule. -/
theorem independent_product_integral (G : (ℂ × ℂ) × (ℂ × ℂ) → ℂ) (hG : Measurable G) :
    (∫ p : GaussianDiagonal × GaussianDiagonal, G (observations (combineDiagonal p.1,combineDiagonal p.2)) *
      (diagonalDensity 0 p.1 * diagonalDensity 0 p.2)) =
        ∫ p, G p ∂((halfGaussian ℂ).prod (halfGaussian ℂ)).prod ((halfGaussian ℂ).prod (halfGaussian ℂ)) := by
  let μ := halfGaussian ℂ
  let F := G ∘ observations
  have hm : Measurable F := hG.comp observations_measurable
  have he := gaussianPairs_integral_density (x := 0) (y := 0) (by norm_num) (by norm_num) F hm
  push_cast at he
  refine he.symm.trans ?_
  rw [gaussianPairLaw_zero,Measure.map_prod_map _ _ packPair_measurable packPair_measurable,
    integral_map (packPair_measurable.prodMap packPair_measurable).aemeasurable hm.aestronglyMeasurable]
  change (∫ p, G (regroup p) ∂(μ.prod μ).prod (μ.prod μ)) = _
  rw [← integral_map (regroup_preserving μ).measurable.aemeasurable hG.aestronglyMeasurable,
    (regroup_preserving μ).map_eq]

theorem densityKernel_zero (F : ℂ × ℂ → ℂ) (hF : Measurable F) :
    densityKernel F 0 0 = ((‖∫ p, F p ∂(halfGaussian ℂ).prod (halfGaussian ℂ)‖^2 : ℝ) : ℂ) := by
  have hm : Measurable (fun p : (ℂ × ℂ) × (ℂ × ℂ) => F p.1 * star (F p.2)) := by fun_prop
  refine (independent_product_integral _ hm).trans ?_
  change (∫ p : (ℂ × ℂ) × (ℂ × ℂ), F p.1 * conj (F p.2) ∂_) = _
  rw [integral_prod_mul F (fun p => conj (F p)),integral_conj,Complex.mul_conj']
  norm_cast

end Grothendieck
