import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Angle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic.Linarith

open Set Metric MeasureTheory RealInnerProductSpace
open scoped Interval

namespace Bloch

/-- Chord estimate for arbitrary parametrizations and a positive weight.
The excess integral measures speed in excess of the signed radial derivative. -/
theorem chord_turning_bound {a b l h u k B : ℝ} {γ v : ℝ → ℂ} {s W : ℝ → ℝ}
    (hab : a ≤ b) (hu : 0 < u) (hul : u ≤ l)
    (hra : ‖γ a‖ = u) (hlr : l ≤ ‖γ b‖) (hrh : ‖γ b‖ ≤ h)
    (hk : 0 < k) (hB : 0 ≤ B)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt γ (v t) t)
    (hrd : ∀ t ∈ uIcc a b, HasDerivAt (fun x => ‖γ x‖) (s t) t)
    (hv : IntervalIntegrable v volume a b)
    (hs : IntervalIntegrable s volume a b)
    (hW : IntervalIntegrable (fun t => W t * (‖v t‖ - s t)) volume a b)
    (hspeed : ∀ t ∈ Icc a b, s t ≤ ‖v t‖)
    (hwmin : ∀ t ∈ Icc a b, k ≤ W t)
    (hbudget : (∫ t in a..b, W t * (‖v t‖ - s t)) ≤ B) :
    1 - Real.cos (InnerProductGeometry.angle (γ b) (γ a)) ≤
      (2 * (h-u) * (B/k) + (B/k)^2) / (2*l*u) := by
  let e := B / k
  have he : 0 ≤ e := div_nonneg hB hk.le
  have hi := intervalIntegral.integral_mono_on hab ((hv.norm.sub hs).const_mul k) hW
    (fun t ht => mul_le_mul_of_nonneg_right (hwmin t ht) (sub_nonneg.mpr (hspeed t ht)))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hv.norm hs,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hrd hs, hra] at hi
  have hlen : (∫ t in a..b, ‖v t‖) - (‖γ b‖ - u) ≤ e :=
    (le_div_iff₀ hk).2 (by linarith)
  have hc := intervalIntegral.norm_integral_le_integral_norm (f := v) (μ := volume) hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hv] at hc
  have hch : ‖γ b - γ a‖ ≤ ‖γ b‖ - u + e := by linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hch 2
  rw [norm_sub_sq_real, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm, hra] at hsq
  have hcos := Real.cos_le_one (InnerProductGeometry.angle (γ b) (γ a))
  have hlpos : 0 < l := hu.trans_le hul
  apply (le_div_iff₀ (by positivity)).mpr
  change (1 - _) * _ ≤ 2 * (h - u) * e + e ^ 2
  nlinarith only [hsq, mul_nonneg (sub_nonneg.mpr hlr)
    (mul_nonneg hu.le (sub_nonneg.mpr hcos)), mul_nonneg (sub_nonneg.mpr hrh) he]

private theorem two_mul_le_weighted {A D q c : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hq : q^2 = A*D) : 2*c*q ≤ c^2*A + D := by
  rcases hA.eq_or_lt with he | hp
  · have hq0 : q = 0 := by rw [← he, zero_mul] at hq; nlinarith
    simpa [← he, hq0] using hD
  · apply (mul_le_mul_iff_of_pos_right hp).mp
    nlinarith only [sq_nonneg (c * A - q), hq]

/-- Angular turning cost on a unit-speed path written in polar coordinates.
The primitive P differentiates to the radial reciprocal weight. The squared
estimate is obtained by integrating a quadratic in one arbitrary real scalar. -/
theorem angular_turning_bound {a b B K : ℝ} {r s φ q W P : ℝ → ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hr : ∀ t ∈ Icc a b, 0 < r t) (hw : ∀ t ∈ Icc a b, 0 < W (r t))
    (harc : ∀ t ∈ Icc a b, (s t)^2 + (r t)^2 * (q t)^2 = 1)
    (hrec : ∀ t ∈ Icc a b, 1 ≤ K * (W (r t))^2 * (r t)^2)
    (hφ : ∀ t ∈ uIcc a b, HasDerivAt φ (q t) t)
    (hr' : ∀ t ∈ uIcc a b, HasDerivAt r (s t) t)
    (hP : ∀ t ∈ uIcc a b, HasDerivAt P (1 / (W (r t) * (r t)^2)) (r t))
    (hqi : IntervalIntegrable q volume a b)
    (hpi : IntervalIntegrable (fun t => s t / (W (r t) * (r t)^2)) volume a b)
    (hji : IntervalIntegrable (fun t => W (r t) * (1-s t)) volume a b)
    (hbudget : (∫ t in a..b, W (r t) * (1-s t)) ≤ B) :
    (φ b - φ a)^2 ≤ B * (2 * (P (r b) - P (r a)) + K*B) := by
  let J (t : ℝ) := W (r t) * (1 - s t)
  let V (t : ℝ) := s t / (W (r t) * (r t)^2)
  have hprim (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt (P ∘ r) (V t) t := by
    simpa only [V, one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using (hP t ht).comp t (hr' t ht)
  have ip := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hpi
  have iq := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ hqi
  have quad (c : ℝ) : 0 ≤ B * (c*c) + (-2*(φ b-φ a))*c + (2*(P (r b)-P (r a))+K*B) := by
    have point (t : ℝ) (ht : t ∈ Icc a b) :
        (2*c)*q t ≤ (c^2+K) * J t + 2 * V t := by
      have hrr := hr t ht
      have hww := hw t ht
      have he := harc t ht
      have hn : 0 ≤ (r t)^2 * (q t)^2 := by positivity
      have slo : 0 ≤ 1 - s t := by nlinarith [sq_nonneg (s t - 1)]
      have shi : 0 ≤ 1 + s t := by nlinarith [sq_nonneg (s t + 1)]
      have hh : 0 < W (r t) * (r t)^2 := by positivity
      let D := (1 + s t) / (W (r t) * (r t)^2)
      have hprod : (q t)^2 = J t * D := by
        dsimp [D,J]
        field_simp
        nlinarith only [he]
      have hC := two_mul_le_weighted (c := c) (mul_nonneg hww.le slo) (div_nonneg shi hh.le) hprod
      have hcap : 1 / (W (r t) * (r t)^2) ≤ K * W (r t) := by
        rw [div_le_iff₀ hh]
        nlinarith only [hrec t ht]
      have hsl := mul_le_mul_of_nonneg_left hcap slo
      dsimp [D, J, V] at *
      simp only [div_eq_mul_inv] at *
      nlinarith only [hC, hsl]
    have hi := intervalIntegral.integral_mono_on hab (hqi.const_mul (2*c))
      ((hji.const_mul (c^2+K)).add (hpi.const_mul 2)) point
    rw [intervalIntegral.integral_add (hji.const_mul _) (hpi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, iq, ip] at hi
    have hJ : (∫ t in a..b, J t) ≤ B := hbudget
    have bound := mul_le_mul_of_nonneg_left hJ (show 0 ≤ c^2+K by positivity)
    dsimp only [Function.comp_apply] at hi
    nlinarith only [hi, bound]
  have result := discrim_le_zero quad
  unfold discrim at result
  nlinarith only [result]

end Bloch
