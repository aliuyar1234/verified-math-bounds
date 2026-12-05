import SpencerDiscrepancy.FiniteSigns
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Scalar estimates for checking the two-point exponential moment by rational polynomials. -/

namespace SpencerDiscrepancy.Moments

open Set Finset

noncomputable section

def expPoly (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range (n+1), x^k / k.factorial

theorem expPoly_odd_le (k : ℕ) (x : ℝ) : expPoly (2*k+1) x ≤ Real.exp x := by
  by_cases hx : 0 = x
  · subst x
    simp [expPoly, zero_pow_eq, ite_div]
  have hDer (j : ℕ) : iteratedDeriv j Real.exp = Real.exp := by
    simpa using iteratedDeriv_exp_const_mul j 1
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2*k+1) hx
    (Real.contDiff_exp.contDiffOn)
  have he : taylorWithinEval Real.exp (2*k+1) (uIcc 0 x) 0 x = expPoly (2*k+1) x := by
    rw [taylor_within_apply]
    apply sum_congr rfl
    intro i _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      Real.contDiff_exp.contDiffAt left_mem_uIcc, hDer]
    simp [div_eq_mul_inv, mul_comm]
  rw [he,hDer,sub_zero] at hz
  have hp : 0 ≤ x^(2*k+1+1) := by
    rw [show 2*k+1+1=2*(k+1) by omega, pow_mul]
    positivity
  apply sub_nonneg.mp
  rw [hz]
  positivity

/-- A rational upper enclosure of an exponential at all of the terminal arguments. -/
theorem exp_upper (x : ℝ) (hx : |x/4| ≤ 1) :
    Real.exp x ≤ (expPoly 20 (x/4) + |x/4|^21 * (22/(Nat.factorial 21*21 : ℝ)))^4 := by
  have he := Real.exp_bound hx (n := 21) (by decide)
  have hu : Real.exp (x/4) ≤ expPoly 20 (x/4) + |x/4|^21*(22/(Nat.factorial 21*21 : ℝ)) := by
    have := (abs_le.mp he).2
    unfold expPoly
    norm_num only [Nat.succ_eq_add_one,Nat.cast_ofNat,Nat.reduceAdd] at *
    linarith
  calc Real.exp x = Real.exp (4*(x/4)) := by congr 1; ring
       _ = (Real.exp (x/4))^4 := Real.exp_nat_mul _ _
       _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hu 4

def den (η x : ℝ) := (15+6*η^2*x^2)*(15+η^2)
def num (η x : ℝ) := x*(15+η^2*x^2)*(15+6*η^2)
def mean (η x : ℝ) := num η x / den η x

theorem den_pos (η x : ℝ) : 0 < den η x := by unfold den; positivity

theorem mean_odd (η x : ℝ) : mean η (-x) = -mean η x := by
  simp [mean, num, den, neg_div]

def moment (η x v : ℝ) := ∑ b : Bool, weight (mean η x) b * Real.exp (v * (sign b - x))

theorem endpoint_of_polynomial (η x v c U : ℝ) (hu : Real.exp (-2*v) ≤ U)
    (hrem : num η x ≤ den η x)
    (htest : 0 ≤ den η x*(expPoly 25 ((1-x)*(c*(1+x)-v))-1) -
      (den η x-num η x)*(U-1)/2) :
    moment η x v ≤ Real.exp (c*(1-x^2)) := by
  have hD := den_pos η x
  have he := expPoly_odd_le 12 ((1-x)*(c*(1+x)-v))
  change expPoly 25 _ ≤ _ at he
  have hm := mul_le_mul_of_nonneg_left he hD.le
  have hr := mul_le_mul_of_nonneg_left (sub_le_sub_right hu 1) (sub_nonneg.mpr hrem)
  have hfactor : 1 + ((1-mean η x)/2)*(Real.exp (-2*v)-1) ≤
      Real.exp ((1-x)*(c*(1+x)-v)) := by
    unfold mean
    field_simp [hD]
    rw [neg_mul] at hr
    linarith only [hm,hr,htest]
  have hminus : Real.exp (v*(-1-x)) = Real.exp (v*(1-x)) * Real.exp (-2*v) := by
    rw [← Real.exp_add]; congr 1; ring
  calc moment η x v = (1+((1-mean η x)/2)*(Real.exp (-2*v)-1)) * Real.exp (v*(1-x)) := by
         simp [moment,weight,sign,hminus]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
       _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem moment_reflect (η x v : ℝ) : moment η (-x) v = moment η x (-v) := by
  simp [moment,weight,sign,mean_odd]
  ring_nf

theorem moment_convex {η x : ℝ} (hm : |mean η x| ≤ 1) :
    ConvexOn ℝ Set.univ (moment η x) := by
  refine ⟨convex_univ, ?_⟩
  intro v _ w _ a b ha hb hab
  unfold moment
  simp only [smul_eq_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have h := convexOn_exp.2 (Set.mem_univ (v*(sign j-x))) (Set.mem_univ (w*(sign j-x))) ha hb hab
  simp only [smul_eq_mul] at h
  rw [add_mul, mul_assoc, mul_assoc]
  linear_combination mul_le_mul_of_nonneg_left h (weight_nonneg hm j)

end
end SpencerDiscrepancy.Moments
