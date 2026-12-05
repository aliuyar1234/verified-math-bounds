import DiffBases.Empirical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real MeasureTheory Finset

namespace DiffBases

noncomputable def shortCost (ω : ℝ) (p : ℝ × ℝ) : ℝ :=
  if |p.1-p.2| ≤ 1 then 1-Real.cos (ω*(p.1-p.2)) else 0

private theorem shortCost_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (ω : ℝ) :
    Integrable (shortCost ω) (μ.prod μ) := by
  refine (integrable_const (2:ℝ)).mono' ?_ (Filter.Eventually.of_forall ?_)
  · exact (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop : Measurable (fun p : ℝ × ℝ ↦ 1-cos (ω*(p.1-p.2)))) measurable_const).aestronglyMeasurable
  · intro p
    unfold shortCost
    split_ifs
    · rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
      linarith [neg_one_le_cos (ω*(p.1-p.2))]
    · norm_num

private theorem clique_cost_le_one {n : ℕ} (x w : Fin n → ℝ) (h : CliqueLaw x w) (ω : ℝ) :
    (∑ p : Fin n × Fin n, shortCost ω (x p.1,x p.2)*(w p.1*w p.2)) ≤ 1 := by
  let c i := w i * cos (ω*x i)
  let s i := w i * sin (ω*x i)
  have he (p : Fin n × Fin n) : shortCost ω (x p.1,x p.2)*(w p.1*w p.2) =
      w p.1*w p.2 - c p.1*c p.2 - s p.1*s p.2 := by
    by_cases h1 : w p.1=0
    · simp [c,s,h1]
    by_cases h2 : w p.2=0
    · simp [c,s,h2]
    simp only [shortCost,h.2.2 _ _ h1 h2,ite_true,c,s,mul_sub,cos_sub]
    ring
  simp_rw [he]
  simp only [sum_sub_distrib,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,h.2.1,one_mul]
  nlinarith [sq_nonneg (∑ i, c i), sq_nonneg (∑ i, s i)]

/-- Transfer a spectral bound with one or several nonharmonic frequencies from
terminal cliques to a law on the whole line. -/
theorem line_pruned_spectral_estimate {J : Type*} [Fintype J] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {φ : ℝ → ℝ} (hφ : Integrable φ μ) (k : ℝ)
    (ω q u : J → ℝ) (hq : ∀ j, 0 ≤ q j) (hu : ∀ j, 0 < u j)
    (hbudget : ∀ j, 1-u j^2 ≤ ∫ p, shortCost (ω j) p ∂μ.prod μ)
    (hclique : ∀ n : ℕ, ∀ (x w : Fin n → ℝ), CliqueLaw x w →
      (∑ i, φ (x i)*w i) ≤ k + ∑ j, q j*sqrt (1-
        ∑ p : Fin n × Fin n, shortCost (ω j) (x p.1,x p.2)*(w p.1*w p.2))) :
    (∫ x, φ x ∂μ) ≤ k + ∑ j, q j*u j := by
  classical
  let weight (j : J) := q j/(2*u j)
  let ψ (p : ℝ × ℝ) := ∑ j, weight j*shortCost (ω j) p
  let K := k + ∑ j, weight j*(1+u j^2)
  have hlam (j : J) : 0 ≤ weight j := by dsimp [weight]; exact div_nonneg (hq j) (mul_nonneg (by norm_num) (hu j).le)
  have hψ : Integrable ψ (μ.prod μ) :=
    integrable_finsetSum _ (fun j _ ↦ (shortCost_int μ (ω j)).const_mul _)
  have hdiag (a : ℝ) : ψ (a,a) = 0 := by simp [ψ,shortCost]
  have hfar (a b : ℝ) (hh : 1 < |a-b|) : ψ (a,b) = 0 := by simp [ψ,shortCost,not_le_of_gt hh]
  have htt (n : ℕ) (x w : Fin n → ℝ) (hc : CliqueLaw x w) :
      (∑ i, φ (x i)*w i) + (∑ p : Fin n × Fin n, ψ (x p.1,x p.2)*(w p.1*w p.2)) ≤ K := by
    let C (j : J) := ∑ p : Fin n × Fin n, shortCost (ω j) (x p.1,x p.2)*(w p.1*w p.2)
    have hC (j : J) : C j ≤ 1 := clique_cost_le_one x w hc (ω j)
    have haux (j : J) : q j*sqrt (1-C j)+weight j*C j ≤ weight j*(1+u j^2) := by
      have hh := Real.sq_sqrt (sub_nonneg.mpr (hC j))
      have hweight : weight j*(2*u j) = q j := by dsimp [weight]; field_simp [(hu j).ne']
      nlinarith [mul_nonneg (hlam j) (sq_nonneg (sqrt (1-C j)-u j)),
        congrArg (·*sqrt (1-C j)) hweight,congrArg (weight j*·) hh]
    have eqcost : (∑ p : Fin n × Fin n, ψ (x p.1,x p.2)*(w p.1*w p.2)) = ∑ j, weight j*C j := by
      simp only [ψ, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [C,Finset.mul_sum]
    rw [eqcost]
    have hsum := Finset.sum_le_sum (s:=univ) (fun j _ ↦ haux j)
    rw [Finset.sum_add_distrib] at hsum
    have hc' : (∑ i, φ (x i)*w i) ≤ k + ∑ j, q j*sqrt (1-C j) := hclique n x w hc
    dsimp [K]
    linarith
  have ht := line_pruning_transfer hφ hψ hdiag hfar K htt
  have hψv : (∫ p, ψ p ∂μ.prod μ) = ∑ j, weight j * ∫ p, shortCost (ω j) p ∂μ.prod μ := by
    unfold ψ
    rw [integral_finsetSum _ (fun j _ ↦ (shortCost_int μ (ω j)).const_mul _)]
    simp only [integral_const_mul]
  rw [hψv] at ht
  have haux (j : J) : weight j*(1+u j^2) ≤ q j*u j+weight j*(∫ p, shortCost (ω j) p ∂μ.prod μ) := by
    have hweight : weight j*(2*u j) = q j := by dsimp [weight]; field_simp [(hu j).ne']
    nlinarith [mul_le_mul_of_nonneg_left (hbudget j) (hlam j),congrArg (·*u j) hweight]
  have hsum := Finset.sum_le_sum (s:=univ) (fun j _ ↦ haux j)
  rw [Finset.sum_add_distrib] at hsum
  dsimp [K] at ht
  linarith

end DiffBases
