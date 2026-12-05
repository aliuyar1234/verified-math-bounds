import Grothendieck.ObservableMoments
import Grothendieck.TaylorPreparation

open MeasureTheory Polynomial Filter Complex
open scoped Polynomial ComplexConjugate Topology

namespace Grothendieck

noncomputable def wickMode (n : ℕ) (x y : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℂ)/n.factorial *
    (wickPolynomial y (n-i) i * wickPolynomial x i (n-i))

noncomputable def pairCoefficient (P Q : ℂ[X]) (n : ℕ) (x y : ℂ × ℂ) : ℂ :=
  ∑ d ∈ Finset.range (n+1), ∑ e ∈ Finset.range (n+1), (P^d*Q^e).coeff n *
    (wickMode d x.1 y.1 * wickMode e x.2 y.2)

private theorem prepared_expand (c d : ℕ → ℂ) (P Q : ℂ[X]) (n : ℕ) :
    (prepare c P n * prepare d Q n).coeff n =
    ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1), (P^i*Q^j).coeff n * (c i*d j) := by
  unfold prepare
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (C (c i)*P^i)*(C (d j)*Q^j)=C (c i*d j)*(P^i*Q^j) by rw [map_mul]; ring,
    coeff_C_mul]
  ring

private theorem density_analytic_zero (p : GaussianDiagonal) :
    AnalyticAt ℂ (fun z => diagonalDensity z p) 0 := by
  simp only [diagonalDensity_exp]
  fun_prop (disch := norm_num [Real.pi_ne_zero])

private theorem prepared_density (P Q : ℂ[X]) (hp : P.eval 0=0) (hq : Q.eval 0=0)
    (n : ℕ) (p : GaussianDiagonal × GaussianDiagonal) :
    taylorCoefficient (fun t => diagonalDensity (P.eval t) p.1 * diagonalDensity (Q.eval t) p.2) n =
      (diagonalDensity 0 p.1 * diagonalDensity 0 p.2) *
        pairCoefficient P Q n (observations (combineDiagonal p.1,combineDiagonal p.2)).1
          (observations (combineDiagonal p.1,combineDiagonal p.2)).2 := by
  rw [taylor_prepared_product (density_analytic_zero p.1) (density_analytic_zero p.2) P Q hp hq n,
    prepared_expand]
  simp only [pairCoefficient,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [diagonalDensity_wick_coefficient,diagonalDensity_wick_coefficient]
  dsimp only [observations,wickMode]
  ring

/-- All input preprocessing and Gaussian differentiation have been evaluated.
The remaining moments use four independent standard complex Gaussian samples. -/
theorem densityKernel_polynomial_moment {F : ℂ × ℂ → ℂ} (hF : Measurable F) (hn : ∀ p, ‖F p‖ ≤ 1)
    (P Q : ℂ[X]) (hp : P.eval 0=0) (hq : Q.eval 0=0) (n : ℕ) :
    taylorCoefficient (fun t => densityKernel F (P.eval t) (Q.eval t)) n =
    ∫ p : (ℂ × ℂ) × (ℂ × ℂ), F p.1 * conj (F p.2) * pairCoefficient P Q n p.1 p.2
      ∂((halfGaussian ℂ).prod (halfGaussian ℂ)).prod ((halfGaussian ℂ).prod (halfGaussian ℂ)) := by
  rw [densityKernel_taylorCoefficient hF hn (fun z => (P.hasDerivAt z).differentiableAt)
    (fun z => (Q.hasDerivAt z).differentiableAt) (by simp [hp]) (by simp [hq]) n]
  let G (p : (ℂ × ℂ) × (ℂ × ℂ)) := F p.1 * star (F p.2) * pairCoefficient P Q n p.1 p.2
  have hc : Continuous (fun p : (ℂ × ℂ) × (ℂ × ℂ) => pairCoefficient P Q n p.1 p.2) := by
    unfold pairCoefficient wickMode
    fun_prop
  have hm : Measurable G := ((hF.comp measurable_fst).mul (by fun_prop :
    Measurable (fun p : (ℂ × ℂ) × (ℂ × ℂ) => star (F p.2)))).mul hc.measurable
  refine Eq.trans ?_ (independent_product_integral G hm)
  apply integral_congr_ae
  apply ae_of_all
  intro p
  dsimp only
  rw [prepared_density P Q hp hq n p]
  change diagonalResponse F p * (_ * _) = (diagonalResponse F p * _) * _
  ring

end Grothendieck
