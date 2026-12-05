import Grothendieck.KernelMoments
import Mathlib.Probability.Distributions.Gaussian.Fernique

open MeasureTheory Polynomial ProbabilityTheory Complex
open scoped Polynomial ComplexConjugate

namespace Grothendieck

noncomputable abbrev standardInput := (halfGaussian ℂ).prod (halfGaussian ℂ)

noncomputable def weightedObservable (F : ℂ × ℂ → ℂ) (a b c d : ℕ) (p : ℂ × ℂ) : ℂ :=
  F p*(wickPolynomial p.1 a b * wickPolynomial p.2 c d)

noncomputable def projectionEnergy (F : ℂ × ℂ → ℂ) (a b c d : ℕ) : ℝ :=
  ‖∫ p, weightedObservable F a b c d p ∂standardInput‖^2

private theorem weighted_measurable {F : ℂ × ℂ → ℂ} (hF : Measurable F) (a b c d : ℕ) :
    Measurable (weightedObservable F a b c d) := hF.mul
      (((wickPolynomial_continuous _ _).measurable.comp measurable_fst).mul
       ((wickPolynomial_continuous _ _).measurable.comp measurable_snd))

private theorem weighted_integrable {F : ℂ × ℂ → ℂ} (hF : Measurable F) (hn : ∀ p, ‖F p‖ ≤ 1) (a b c d : ℕ) :
    Integrable (weightedObservable F a b c d) standardInput := by
  have : IsGaussian (halfGaussian ℂ) := by
    change IsGaussian ((stdGaussian ℂ).map (Real.sqrt (1/2) • ContinuousLinearMap.id ℝ ℂ))
    infer_instance
  have h (k : ℕ) : Integrable (fun z : ℂ => ‖z‖^k) (halfGaussian ℂ) :=
    (IsGaussian.memLp_id (halfGaussian ℂ) k (by simp)).integrable_norm_pow'
  have hmul := (wickPolynomial_integrable _ h a b).norm.mul_prod (wickPolynomial_integrable _ h c d).norm
  refine hmul.mono' (weighted_measurable hF a b c d).aestronglyMeasurable (ae_of_all _ ?_)
  intro p
  simp only [weightedObservable,norm_mul]
  exact mul_le_of_le_one_left (by positivity) (hn p)

private noncomputable def modeWeight (n k : ℕ) : ℂ := n.choose k / (n.factorial : ℂ)

private noncomputable def modePair (F : ℂ × ℂ → ℂ) (d e : ℕ) (p : (ℂ × ℂ) × (ℂ × ℂ)) : ℂ :=
  F p.1 * conj (F p.2) * (wickMode d p.1.1 p.2.1 * wickMode e p.1.2 p.2.2)

private theorem mode_expand (F : ℂ × ℂ → ℂ) (d e : ℕ) (p : (ℂ × ℂ) × (ℂ × ℂ)) :
    modePair F d e p =
    ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (e+1), (modeWeight d i*modeWeight e j) *
      (weightedObservable F i (d-i) j (e-j) p.1 * conj (weightedObservable F i (d-i) j (e-j) p.2)) := by
  unfold modePair wickMode
  conv_lhs =>
    rhs
    rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [weightedObservable,modeWeight,map_mul,wickPolynomial_conj]
  ring

private theorem modeTerm_integrable {F : ℂ × ℂ → ℂ} (hF : Measurable F) (hn : ∀ p, ‖F p‖ ≤ 1) (d e i j : ℕ) :
    Integrable (fun p : (ℂ × ℂ) × (ℂ × ℂ) => (modeWeight d i*modeWeight e j) *
      (weightedObservable F i (d-i) j (e-j) p.1 * conj (weightedObservable F i (d-i) j (e-j) p.2)))
      (standardInput.prod standardInput) := by
  let H := weightedObservable F i (d-i) j (e-j)
  have hh : Integrable H standardInput := weighted_integrable hF hn _ _ _ _
  have hc : Integrable (fun p => conj (H p)) standardInput := by
    refine hh.norm.mono' ((Complex.continuous_conj.measurable.comp (weighted_measurable hF _ _ _ _)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun p => (Complex.norm_conj (H p)).le
  exact (hh.mul_prod hc).const_mul _

private theorem mode_integrable {F : ℂ × ℂ → ℂ} (hF : Measurable F) (hn : ∀ p, ‖F p‖ ≤ 1) (d e : ℕ) :
    Integrable (modePair F d e) (standardInput.prod standardInput) := by
  rw [show modePair F d e = _ from funext (mode_expand F d e)]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => modeTerm_integrable hF hn d e i j

private theorem mode_integral {F : ℂ × ℂ → ℂ} (hF : Measurable F) (hn : ∀ p, ‖F p‖ ≤ 1) (d e : ℕ) :
    (∫ p, modePair F d e p ∂standardInput.prod standardInput) =
    ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (e+1),
      (modeWeight d i*modeWeight e j) * (projectionEnergy F i (d-i) j (e-j) : ℂ) := by
  simp_rw [mode_expand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => modeTerm_integrable hF hn d e i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => modeTerm_integrable hF hn d e i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,integral_prod_mul (weightedObservable F i (d-i) j (e-j))
    (fun p => conj (weightedObservable F i (d-i) j (e-j) p)),integral_conj,Complex.mul_conj']
  simp [projectionEnergy]

/-- Every Taylor coefficient is a finite sum of squared two-input projections,
multiplied by the exact polynomial preprocessing coefficients. -/
theorem densityKernel_energy_formula {F : ℂ × ℂ → ℂ} (hF : Measurable F) (hn : ∀ p, ‖F p‖ ≤ 1)
    (P Q : ℂ[X]) (hp : P.eval 0=0) (hq : Q.eval 0=0) (n : ℕ) :
    taylorCoefficient (fun t => densityKernel F (P.eval t) (Q.eval t)) n =
    ∑ d ∈ Finset.range (n+1), ∑ e ∈ Finset.range (n+1), (P^d*Q^e).coeff n *
      (∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (e+1),
      ((d.choose i : ℂ)/d.factorial * ((e.choose j : ℂ)/e.factorial)) *
        (projectionEnergy F i (d-i) j (e-j) : ℂ)) := by
  rw [densityKernel_polynomial_moment hF hn P Q hp hq n]
  let μ := standardInput.prod standardInput
  have he (p : (ℂ × ℂ) × (ℂ × ℂ)) : F p.1 * conj (F p.2) * pairCoefficient P Q n p.1 p.2 =
      ∑ d ∈ Finset.range (n+1), ∑ e ∈ Finset.range (n+1), (P^d*Q^e).coeff n*modePair F d e p := by
    simp only [pairCoefficient,Finset.mul_sum,modePair,mul_left_comm,mul_assoc]
  simp_rw [he]
  change (∫ p, _ ∂μ) = _
  rw [integral_finsetSum _ (fun d _ => integrable_finsetSum _ fun e _ =>
    (mode_integrable hF hn d e).const_mul ((P^d*Q^e).coeff n))]
  apply Finset.sum_congr rfl
  intro d _
  rw [integral_finsetSum _ (fun e _ => (mode_integrable hF hn d e).const_mul _)]
  apply Finset.sum_congr rfl
  intro e _
  rw [integral_const_mul,mode_integral hF hn]
  rfl

end Grothendieck
