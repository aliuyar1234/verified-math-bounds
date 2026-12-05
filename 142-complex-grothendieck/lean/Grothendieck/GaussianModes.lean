import Grothendieck.IntegralTaylor
import Grothendieck.PolarMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open MeasureTheory Complex
open scoped Real ComplexConjugate

namespace Grothendieck

/-- Gaussian integral in one complex coordinate with two independent linear terms. -/
theorem gaussian_linear_integral {b : ℂ} (hb : 0 < b.re) (u v : ℂ) :
    (∫ z : ℂ, Complex.exp (-b*(z*conj z) + u*z + v*conj z)) =
      (π : ℂ)/b * Complex.exp (u*v/b) := by
  let f (z : ℂ) := Complex.exp (-b*(z*conj z)+u*z+v*conj z)
  have he (z : ℝ × ℝ) : f (Complex.measurableEquivRealProd.symm z) =
      Complex.exp (-b*(z.1 : ℂ)^2+(u+v)*z.1+0) *
      Complex.exp (-b*(z.2 : ℂ)^2+(I*(u-v))*z.2+0) := by
    have hc : Complex.measurableEquivRealProd.symm z = ↑z.1+↑z.2*I := by
      apply Complex.ext <;> simp
    rw [hc]
    dsimp [f]
    rw [← Complex.exp_add]
    congr 1
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  have hh : (-b).re < 0 := by simpa using hb
  change (∫ z : ℂ, f z) = _
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp' f]
  simp_rw [he]
  rw [Measure.volume_eq_prod,integral_prod_mul
    (fun x : ℝ => Complex.exp (-b*(x : ℂ)^2+(u+v)*x+0))
    (fun y : ℝ => Complex.exp (-b*(y : ℂ)^2+(I*(u-v))*y+0)),
    integral_cexp_quadratic hh,integral_cexp_quadratic hh]
  simp only [neg_neg,zero_sub]
  rw [mul_mul_mul_comm,← Complex.cpow_add _ _ (div_ne_zero (by exact_mod_cast Real.pi_ne_zero) hb'),
    show (1/2:ℂ)+1/2=1 by norm_num,Complex.cpow_one,← Complex.exp_add]
  congr 2
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The generating integral for the two-variable complex Hermite polynomials. -/
noncomputable def mehler (t z w : ℂ) : ℂ :=
  (1-t^2)⁻¹ * Complex.exp ((t*(z*conj w+conj z*w)-t^2*(z*conj z+w*conj w))/(1-t^2))

noncomputable def wickShift (z w u v : ℂ) : ℂ :=
  (z+u)*(conj w-conj v) + (conj z-conj u)*(w+v)

/-- Integrating one auxiliary Gaussian converts the bilinear exponential into
one more ordinary shifted Gaussian integral. -/
theorem mehler_iterated_integral {t : ℂ} (ht : 0 < (1-t^2).re) (z w : ℂ) :
    (∫ v : ℂ, (∫ u : ℂ, Complex.exp (-(u*conj u) -(v*conj v) + t*wickShift z w u v))) =
      (π : ℂ)^2 * mehler t z w := by
  let A (v : ℂ) := t*(conj w-conj v)
  let B (v : ℂ) := -t*(w+v)
  let H (v : ℂ) := -(v*conj v) + t*(z*(conj w-conj v)+conj z*(w+v))
  have inner (v : ℂ) : (∫ u : ℂ, Complex.exp (-(u*conj u) -(v*conj v)+t*wickShift z w u v)) =
      (π : ℂ)*Complex.exp (H v + A v*B v) := by
    have he (u : ℂ) : -(u*conj u) -(v*conj v)+t*wickShift z w u v =
        H v+(-1*(u*conj u)+A v*u+B v*conj u) := by dsimp [H,A,B,wickShift]; ring
    simp_rw [he,Complex.exp_add (H v)]
    rw [integral_const_mul,gaussian_linear_integral (b := 1) (by simp)]
    rw [Complex.exp_add]
    simp [mul_left_comm]
  let a := t*conj z - t^2*conj w
  let b := -t*z + t^2*w
  let c := t*(z*conj w+conj z*w) - t^2*(w*conj w)
  have e (v : ℂ) : H v+A v*B v = c+(-(1-t^2)*(v*conj v)+a*v+b*conj v) := by
    dsimp [H,A,B,a,b,c]; ring
  simp_rw [inner,e,Complex.exp_add c,← mul_assoc (π : ℂ) (Complex.exp c)]
  rw [integral_const_mul,gaussian_linear_integral ht]
  have h0 : 1-t^2 ≠ 0 := by intro h; simp [h] at ht
  have alg : c+a*b/(1-t^2) = (t*(z*conj w+conj z*w)-t^2*(z*conj z+w*conj w))/(1-t^2) := by
    dsimp [a,b,c]; field_simp; ring
  unfold mehler
  rw [← alg,Complex.exp_add]
  ring

private noncomputable def generator (z w t : ℂ) (q : ℂ × ℂ) : ℂ :=
  Complex.exp (-(q.2*conj q.2) -(q.1*conj q.1) + t*wickShift z w q.2 q.1)

private noncomputable def envelope (z w : ℂ) (q : ℂ × ℂ) : ℝ :=
  Real.exp ((‖z‖^2+‖w‖^2)/2) * (Real.exp (-‖q.1‖^2/2)*Real.exp (-‖q.2‖^2/2))

private theorem envelope_integrable (z w : ℂ) : Integrable (envelope z w) := by
  have h : Integrable (fun x : ℂ => Real.exp (-‖x‖^2/2)) := by
    have hh := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := 1/2) (by norm_num)
      0 0).norm
    convert! hh using 1
    funext x
    simp [Complex.norm_exp,Complex.mul_re,div_eq_mul_inv,← Complex.ofReal_pow]
    ring
  rw [Measure.volume_eq_prod]
  exact (h.mul_prod h).const_mul _

private theorem generator_bound (z w : ℂ) {t : ℂ} (ht : ‖t‖ ≤ 1/4) (q : ℂ × ℂ) :
    ‖generator z w t q‖ ≤ envelope z w q := by
  let u := q.2
  let v := q.1
  have han (x y : ℂ) : ‖conj x-conj y‖ ≤ ‖x‖+‖y‖ := by simpa using norm_sub_le (conj x) (conj y)
  have hsum : ‖wickShift z w u v‖ ≤ 2*((‖z‖+‖u‖)*(‖w‖+‖v‖)) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,two_mul]
    exact add_le_add (mul_le_mul (norm_add_le _ _) (han _ _) (norm_nonneg _) (by positivity))
      (mul_le_mul (han _ _) (norm_add_le _ _) (norm_nonneg _) (by positivity))
  have hs : ‖wickShift z w u v‖ ≤ 2*(‖z‖^2+‖u‖^2+‖w‖^2+‖v‖^2) := by
    nlinarith [sq_nonneg (‖z‖+‖u‖-(‖w‖+‖v‖)), sq_nonneg (‖z‖-‖u‖),sq_nonneg (‖w‖-‖v‖)]
  have hre : (t*wickShift z w u v).re ≤ 1/4*(2*(‖z‖^2+‖u‖^2+‖w‖^2+‖v‖^2)) :=
    (Complex.re_le_norm _).trans (by rw [norm_mul]; exact mul_le_mul ht hs (norm_nonneg _) (by norm_num))
  simp only [generator,Complex.norm_exp,envelope,← Real.exp_add, Complex.add_re,Complex.sub_re,
    Complex.neg_re,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re,Real.exp_le_exp]
  dsimp [u,v] at hre
  linarith

private theorem mehler_eq (z w : ℂ) {t : ℂ} (ht : ‖t‖ ≤ 1/4) :
    (∫ q, generator z w t q) = (π : ℂ)^2 * mehler t z w := by
  have hi := (envelope_integrable z w).mono'
    (show AEStronglyMeasurable (generator z w t) volume by
      apply Measurable.aestronglyMeasurable; unfold generator wickShift; fun_prop)
    (ae_of_all _ (generator_bound z w ht))
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  apply mehler_iterated_integral
  have hh := Complex.re_le_norm (t^2)
  rw [norm_pow] at hh
  simp only [Complex.sub_re,Complex.one_re]
  nlinarith [sq_nonneg (1/4-‖t‖),mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1/4+‖t‖ by positivity)]

/-- The coefficient of order n in the Mehler kernel requires only n-th Gaussian
polynomial moments. This formula involves no infinite Hermite basis. -/
theorem mehler_coefficient (z w : ℂ) (n : ℕ) :
    (π : ℂ)^2 * taylorCoefficient (fun t => mehler t z w) n =
      ∫ q : ℂ × ℂ, Complex.exp (-(q.2*conj q.2) -(q.1*conj q.1)) *
        (wickShift z w q.2 q.1)^n / n.factorial := by
  let f (t : ℂ) := ∫ q, generator z w t q
  have he {t : ℂ} (ht : ‖t‖ < 1/4) : f =ᶠ[nhds t] (fun s => (π : ℂ)^2*mehler s z w) := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const ht] with s hs
    exact mehler_eq _ _ hs.le
  have hf : DifferentiableOn ℂ f (Metric.closedBall 0 (1/8)) := by
    intro t ht
    rw [Metric.mem_closedBall,dist_zero_right] at ht
    have ht' : ‖t‖ < 1/4 := by linarith
    have hne : 1-t^2 ≠ 0 := by
      intro h
      have hh := congrArg norm (sub_eq_zero.mp h)
      rw [norm_one,norm_pow] at hh
      nlinarith [norm_nonneg t,mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1/8+‖t‖ by positivity)]
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.congr_of_eventuallyEq _ (he ht')
    unfold mehler
    fun_prop (disch := assumption)
  have hh := taylorCoefficient_integral volume (generator z w)
    (by change Measurable (fun q : ℂ × (ℂ × ℂ) => _); unfold generator wickShift; fun_prop)
    (r := 1/8) (by norm_num) (by intro q; unfold generator; fun_prop) hf
    _ (envelope_integrable z w) (fun t ht => generator_bound _ _ (by
      rw [Metric.mem_sphere,dist_zero_right] at ht
      rw [ht]; norm_num)) n
  have hu := (he (t := 0) (by norm_num)).iteratedDeriv_eq n
  rw [iteratedDeriv_const_mul_field] at hu
  have hleft : taylorCoefficient f n = (π : ℂ)^2*taylorCoefficient (fun t => mehler t z w) n := by
    unfold taylorCoefficient; rw [hu]; ring
  rw [← hleft]
  refine hh.trans (integral_congr_ae (ae_of_all _ fun q => ?_))
  unfold generator taylorCoefficient
  simp_rw [Complex.exp_add (-(q.2*conj q.2) -(q.1*conj q.1)),mul_comm _ (wickShift z w q.2 q.1)]
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_cexp_const_mul]
  simp
  ring

/-- Finite Mehler formula for each Taylor coefficient, with separate polynomials
in the left and right observations. -/
theorem mehler_wick_coefficient (z w : ℂ) (n : ℕ) :
    taylorCoefficient (fun t => mehler t z w) n =
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℂ)/n.factorial *
        (wickPolynomial w (n-i) i * wickPolynomial z i (n-i)) := by
  let c (i : ℕ) : ℂ := n.choose i / (n.factorial : ℂ)
  have ex (q : ℂ × ℂ) : Complex.exp (-(q.2*conj q.2) -(q.1*conj q.1)) *
        (wickShift z w q.2 q.1)^n / n.factorial =
      ∑ i ∈ Finset.range (n+1), c i *
        (shiftedMoment w (n-i) i q.1 * shiftedMoment z i (n-i) q.2) := by
    rw [wickShift,add_pow,Finset.mul_sum,Finset.sum_div]
    simp only [shiftedMoment,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow,
      Complex.mul_conj',sub_eq_add_neg,Complex.exp_add]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_pow,c]
    ring
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (π : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero))
  rw [mehler_coefficient]
  simp_rw [ex]
  rw [Measure.volume_eq_prod,integral_finsetSum _ (fun i _ =>
    ((shiftedMoment_integrable w (n-i) i).mul_prod (shiftedMoment_integrable z i (n-i))).const_mul (c i)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_prod_mul (shiftedMoment w (n-i) i) (shiftedMoment z i (n-i)),
    shiftedMoment_integral,shiftedMoment_integral]
  dsimp [c]; ring

end Grothendieck
