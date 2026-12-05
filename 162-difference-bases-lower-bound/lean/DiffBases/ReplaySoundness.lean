import DiffBases.Certificate.Bounds
import DiffBases.CircleWindow
import DiffBases.MassCaps

namespace DiffBases.Certificate

open MeasureTheory Real

/-- The ceiling of the fixed-point quadratic root bounds the real arc estimate. -/
theorem massCap_sound (u k v : ℤ) (hk : 0 ≤ k) (hv : 0 ≤ v)
    {a w : ℝ} (ha : 0 ≤ a) (hc : a*(1-decode k*w) ≤ decode u)
    (hm : 2*a^2*w ≤ decode v) : a ≤ decode (massCap u k v) := by
  have hn {b : ℤ} (hb : 0 ≤ b) : 0 ≤ decode b := by
    unfold decode unit
    positivity
  let d := mulUp u u + mulUp (2*k) v
  have hu2 := mulUp_sound u u
  have hkv := mulUp_sound (2*k) v
  have he : decode (2*k) = 2*decode k := by unfold decode; push_cast; ring
  rw [he] at hkv
  have hrad : (decode u)^2 + 2*decode k*decode v ≤ decode d := by
    have e : decode d = decode (mulUp u u) + decode (mulUp (2*k) v) := by
      unfold d decode; push_cast; ring
    rw [e]
    nlinarith
  have hkn := hn hk
  have hvn := hn hv
  have hdn : 0 ≤ decode d := le_trans (by positivity) hrad
  have hd : 0 ≤ d := by
    unfold decode unit at hdn
    exact_mod_cast nonneg_of_mul_nonneg_left (show 0 ≤ (d:ℝ)*(1/100000000000000) by linarith) (by norm_num : (0:ℝ)<1/100000000000000)
  have hc' := arc_mass_cap ha (hn hk) (hn hv) hc hm
  have hs := (Real.sqrt_le_sqrt hrad).trans (sqrtUp_sound d hd).le
  have hhalf : u + sqrtUp d ≤ 2*((u + sqrtUp d + 1)/2) := by omega
  have hreal : decode u + decode (sqrtUp d) ≤ 2*decode (massCap u k v) := by
    change decode u + decode (sqrtUp d) ≤ 2 * decode ((u+sqrtUp d+1)/2)
    unfold decode unit
    push_cast
    have hcast : (u:ℝ) + (sqrtUp d:ℝ) ≤ 2*(((u+sqrtUp d+1)/2:ℤ):ℝ) := by exact_mod_cast hhalf
    linarith
  linarith

/-- Scaled seed samples lie in the closed unit interval. -/
theorem seed_pair_quarter {y z : ℝ} (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    (y-z)^2/4 ≤ min 1 ((y-z)^2) := by
  have h := (abs_sub y z).trans (add_le_add hy hz)
  have hh := mul_self_le_mul_self (abs_nonneg (y-z)) h
  rw [← sq, sq_abs] at hh
  exact le_min (by nlinarith) (by nlinarith [sq_nonneg (y-z)])

/-- Upper bound on the loss from clipping a seed-pair squared difference at one. -/
theorem seed_pair_excess {y z : ℝ} (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    max 0 ((y-z)^2-1) ≤ 2*|y*z| *(|y|+|z|)+y^2*z^2 := by
  let a := |y|
  let b := |z|
  have ha : 0 ≤ a := abs_nonneg y
  have hb : 0 ≤ b := abs_nonneg z
  have hsq : (y-z)^2 ≤ (a+b)^2 := by
    rw [← sq_abs (y-z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub y z) 2
  rw [abs_mul, ← sq_abs y, ← sq_abs z]
  change _ ≤ 2*(a*b)*(a+b)+a^2*b^2
  apply max_le (by positivity)
  have h1 : 0 ≤ 1-a^2 := by nlinarith [mul_self_le_mul_self ha hy]
  have h2 : 0 ≤ 1-b^2 := by nlinarith [mul_self_le_mul_self hb hz]
  rcases le_total (a+b) 1 with h | h
  · have hh := mul_self_le_mul_self (add_nonneg ha hb) h
    nlinarith [show 0 ≤ 2*(a*b)*(a+b)+a^2*b^2 by positivity]
  · nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr h)]

/-- Interpolation between a narrower window and the entire larger ball. -/
theorem probe_interpolation {r t z : ℝ} (hr : 0 < r) (ht : r ≤ t) :
    window t z ≤ (r^2/t^2)*window r z +
      (1-r^2/t^2)*(if |z| ≤ t then (1:ℝ) else 0) := by
  have ht' : 0 < t := hr.trans_le ht
  have hr2 := sq_pos_of_pos hr
  have ht2 := sq_pos_of_pos ht'
  have hrt := pow_le_pow_left₀ hr.le ht 2
  by_cases hz : |z| ≤ t
  · simp only [hz, ↓reduceIte, mul_one]
    unfold window
    have hl := le_max_right (0:ℝ) (1-z^2/r^2)
    have hmul := mul_le_mul_of_nonneg_left hl (div_nonneg hr2.le ht2.le)
    apply max_le
    · have hratio : r^2/t^2 ≤ 1 := (div_le_one ht2).mpr hrt
      exact add_nonneg (mul_nonneg (by positivity) (le_max_left _ _)) (sub_nonneg.mpr hratio)
    · have he : (r^2/t^2)*(1-z^2/r^2)+(1-r^2/t^2) = 1-z^2/t^2 := by field_simp; ring
      linarith
  · simp only [hz, ↓reduceIte, mul_zero,add_zero]
    have hz2 := pow_le_pow_left₀ ht'.le (le_of_not_ge hz) 2
    rw [sq_abs] at hz2
    rw [window,max_eq_left (sub_nonpos.mpr ((one_le_div ht2).mpr hz2))]
    exact mul_nonneg (div_nonneg hr2.le ht2.le) (le_max_left _ _)

/-- Algebra for the seed, mixed, and bulk pairs in a coupled probe. -/
theorem probe_four_parts {I core cross N B h a A C : ℝ} (hN : 0 ≤ N)
    (hNA : N ≤ A) (hBC : B ≤ C)
    (hsplit : I ≤ core + cross + N*B + h*(1-a-N)) :
    I ≤ core + cross + A*max 0 (C-h) + h*(1-a) := by
  have hpos := le_max_left (0:ℝ) (C-h)
  have hbound : B-h ≤ max 0 (C-h) := (sub_le_sub_right hBC _).trans (le_max_right _ _)
  have hp := (mul_le_mul_of_nonneg_left hbound hN).trans (mul_le_mul_of_nonneg_right hNA hpos)
  linarith

end DiffBases.Certificate
