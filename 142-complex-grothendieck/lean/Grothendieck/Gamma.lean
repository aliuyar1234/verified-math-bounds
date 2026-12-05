import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open Real MeasureTheory

namespace Grothendieck

noncomputable def haagerupGamma : ℝ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t ^ 2 / Real.sqrt (1 + Real.sin t ^ 2)

noncomputable def haagerupConstant : ℝ := haagerupGamma⁻¹

private def horner : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: as, x => a + x * horner as x

private def seriesCoeffs : List ℚ := [
  1 / 1,
  1 / 2,
  3 / 8,
  5 / 16,
  35 / 128,
  63 / 256,
  231 / 1024,
  429 / 2048,
  6435 / 32768,
  12155 / 65536,
  46189 / 262144,
  88179 / 524288,
  676039 / 4194304,
  1300075 / 8388608,
  5014575 / 33554432,
  9694845 / 67108864,
  300540195 / 2147483648,
  583401555 / 4294967296,
  2268783825 / 17179869184,
  4418157975 / 34359738368,
  34461632205 / 274877906944,
  67282234305 / 549755813888,
  263012370465 / 2199023255552,
  514589420475 / 4398046511104,
  8061900920775 / 70368744177664]

private def residualCoeffs : List ℚ := [
  15801325804719 / 70368744177664,
  30387165009075 / 281474976710656,
  43892571679775 / 562949953421312,
  282166532227125 / 4503599627370496,
  476764140659625 / 9007199254740992,
  1659139209495495 / 36028797018963968,
  2943634081362975 / 72057594037927936,
  169469219255611275 / 4611686018427387904,
  77031463298005125 / 2305843009213693952,
  282448698759352125 / 9223372036854775808,
  521319598281547065 / 18446744073709551616,
  3870403078150879725 / 147573952589676412928,
  7217778713308397325 / 295147905179352825856,
  27030142954697439375 / 1180591620717411303424,
  50792905991794089375 / 2361183241434822606848,
  765957022356254867775 / 37778931862957161709568,
  2895691182078524500125 / 151115727451828646838272,
  10974426244684155878625 / 604462909807314587353088,
  20842902557733474343125 / 1208925819614629174706176,
  158665349135664869281875 / 9671406556917033397649408,
  302521932352001017430775 / 19342813113834066795298816,
  1155596201220376557266625 / 77371252455336267181195264,
  2210608593823892485757625 / 154742504910672534362390528,
  67759959071558443585179375 / 4951760157141521099596496896,
  64994246456392792826600625 / 4951760157141521099596496896]

private theorem residual_identity (x : ℝ) :
    1 - (1 - x) * horner seriesCoeffs x ^ 2 = x ^ 25 * horner residualCoeffs x := by
  simp only [horner, seriesCoeffs, residualCoeffs, Rat.cast_div, 
    Rat.cast_ofNat, Rat.cast_one]
  ring

private theorem horner_bounds (l : List ℚ) (hl : ∀ a ∈ l, 0 ≤ a)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ horner l x ∧ horner l x ≤ (l.sum : ℝ) := by
  induction l with
  | nil => simp [horner]
  | cons a as ih =>
    obtain ⟨h, h'⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    have ha : 0 ≤ (a : ℝ) := by exact_mod_cast hl a (by simp)
    simp only [horner, List.sum_cons, Rat.cast_add]
    have hmul : x * horner as x ≤ horner as x := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hx' h
    exact ⟨by positivity, by linarith⟩

private theorem approximation {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    let p := horner seriesCoeffs x
    let s := Real.sqrt (1-x)
    p * s ≤ 1 ∧ 1 - (1/2 : ℝ)^25 ≤ p * s := by
  have hx1 : x ≤ 1 := by linarith
  have hp := (horner_bounds seriesCoeffs (by decide +kernel) hx hx1).1
  obtain ⟨hq,hq'⟩ := horner_bounds residualCoeffs (by decide +kernel) hx hx1
  have hsum : residualCoeffs.sum = 1 := by decide +kernel
  rw [hsum] at hq'
  have hpow := pow_le_pow_left₀ hx hx' 25
  have hr := residual_identity x
  have hsq := Real.sq_sqrt (show 0 ≤ 1-x by linarith)
  have hs := Real.sqrt_nonneg (1-x)
  have ht := mul_nonneg hp hs
  have he : 0 ≤ x^25 * horner residualCoeffs x := by positivity
  have he' : x^25 * horner residualCoeffs x ≤ (1/2 : ℝ)^25 := by
    simpa using mul_le_mul hpow hq' hq (by positivity)
  have hid : (horner seriesCoeffs x * Real.sqrt (1-x))^2 = (1-x)*horner seriesCoeffs x^2 := by
    rw [mul_pow, hsq, mul_comm]
  dsimp only
  constructor
  · nlinarith
  · by_cases h : 1 ≤ horner seriesCoeffs x * Real.sqrt (1-x)
    · linarith [show 0 ≤ (1/2 : ℝ)^25 by positivity]
    · have hsmall := mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge h))
      nlinarith

private def moment : ℕ → ℚ
  | 0 => 1
  | n+1 => ((2*n+1 : ℕ) / (2*n+2 : ℚ)) * moment n

private theorem moment_integral (k : ℕ) :
    (∫ t in (0 : ℝ)..(π/2), cos t ^ (2*k)) = π/2 * (moment k : ℝ) := by
  induction k with
  | zero => simp [moment]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, integral_cos_pow, ih]
    simp [moment, Real.cos_pi_div_two, Real.sin_zero]
    ring

private def mean : List ℚ → ℕ → ℚ
  | [], _ => 0
  | a :: as, k => a * moment k + mean as (k+1) / 2

private theorem horner_cont (l : List ℚ) : Continuous (horner l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact continuous_const.add (continuous_id.mul ih)

private theorem mean_integral (l : List ℚ) (k : ℕ) :
    (∫ t in (0 : ℝ)..(π/2), cos t ^ (2*k) * horner l (cos t ^ 2 / 2)) =
      π/2 * (mean l k : ℝ) := by
  induction l generalizing k with
  | nil => simp [horner, mean]
  | cons a as ih =>
    have he (t : ℝ) :
        cos t ^ (2*k) * horner (a::as) (cos t ^ 2 / 2) =
          a * cos t ^ (2*k) + (1/2 : ℝ) *
            (cos t ^ (2*(k+1)) * horner as (cos t ^ 2 / 2)) := by
      rw [horner, show 2*(k+1) = 2*k+2 by omega, pow_add]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, moment_integral, ih]
    · simp [mean]
      ring
    · apply Continuous.intervalIntegrable
      fun_prop
    · apply Continuous.intervalIntegrable
      exact continuous_const.mul ((continuous_cos.pow _).mul
        ((horner_cont as).comp ((continuous_cos.pow 2).div_const 2)))

private noncomputable def approxFun (t : ℝ) : ℝ :=
  cos t ^ 2 * horner seriesCoeffs (cos t ^ 2 / 2) / sqrt 2

private theorem integrand_bounds (t : ℝ) :
    let f := cos t^2 / sqrt (1+sin t^2)
    approxFun t ≤ f ∧ (1 - (1/2 : ℝ)^25)*f ≤ approxFun t := by
  let x := cos t^2/2
  have hc : cos t^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (sin t)]
  have h := approximation (x := x) (by dsimp [x]; positivity) (by dsimp [x]; linarith)
  have hrad : sqrt (1+sin t^2) = sqrt 2 * sqrt (1-x) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    dsimp [x]
    linarith [sin_sq_add_cos_sq t]
  have hs : 0 < sqrt (1+sin t^2) := by positivity
  have ht : 0 < sqrt (2 : ℝ) := by positivity
  dsimp only
  change cos t^2 * horner seriesCoeffs x / _ ≤ _ ∧ _ ≤ cos t^2 * horner seriesCoeffs x / _
  constructor
  · apply (le_div_iff₀ hs).2
    rw [hrad, div_mul_eq_mul_div, div_le_iff₀ ht]
    have := mul_le_mul_of_nonneg_left h.1 (mul_nonneg (sq_nonneg (cos t)) ht.le)
    linarith only [this]
  · rw [mul_div_assoc', div_le_div_iff₀ hs ht, hrad]
    have := mul_le_mul_of_nonneg_left h.2 (mul_nonneg (sq_nonneg (cos t)) ht.le)
    linarith only [this]

private theorem approx_integral :
    (∫ t in (0 : ℝ)..(π/2), approxFun t) = π/2 * (mean seriesCoeffs 1 : ℝ) / sqrt 2 := by
  simpa only [approxFun, intervalIntegral.integral_div, Nat.reduceMul] using
    congrArg (fun r : ℝ => r / sqrt 2) (mean_integral seriesCoeffs 1)


theorem haagerupGamma_bounds :
    (0.71195865 : ℝ) < haagerupGamma ∧ haagerupGamma < 0.71195869 := by
  let f (t : ℝ) := cos t^2 / sqrt (1+sin t^2)
  have hf : Continuous f :=
    (continuous_cos.pow 2).div (Real.continuous_sqrt.comp (continuous_const.add
      (continuous_sin.pow 2))) (fun _ => ne_of_gt (by positivity))
  have hp : Continuous approxFun :=
    ((continuous_cos.pow 2).mul ((horner_cont seriesCoeffs).comp
      ((continuous_cos.pow 2).div_const 2))).div_const _
  have hab : (0 : ℝ) ≤ π/2 := by positivity
  have lo := intervalIntegral.integral_mono_on (μ := volume) hab (hp.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _) (fun t _ => (integrand_bounds t).1)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab ((continuous_const.mul hf).intervalIntegrable _ _)
    (hp.intervalIntegrable _ _) (fun t _ => (integrand_bounds t).2)
  rw [approx_integral] at lo hi
  change (∫ t in (0 : ℝ)..(π/2), (1-(1/2 : ℝ)^25)*f t) ≤ _ at hi
  rw [intervalIntegral.integral_const_mul] at hi
  change _ ≤ haagerupGamma at lo
  change (1-(1/2 : ℝ)^25)*haagerupGamma ≤ _ at hi
  have hmean : mean seriesCoeffs 1 = 106502398841178887146895720512670793/166153499473114484112975882535043072 := by decide +kernel
  rw [hmean] at lo hi
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 : 0 < sqrt (2 : ℝ) := by positivity
  have hslo : 1.41421356237 < sqrt (2 : ℝ) := by nlinarith
  have hshi : sqrt (2 : ℝ) < 1.41421356238 := by nlinarith
  have hl : (0.71195865 : ℝ) < π / 2 * ((106502398841178887146895720512670793/166153499473114484112975882535043072 : ℚ) : ℝ) / sqrt 2 := by
    apply (lt_div_iff₀ hs0).mpr
    push_cast
    linarith only [Real.pi_gt_d20, hshi]
  have hu : π / 2 * ((106502398841178887146895720512670793/166153499473114484112975882535043072 : ℚ) : ℝ) / sqrt 2 < (1-(1/2 : ℝ)^25)*0.71195869 := by
    apply (div_lt_iff₀ hs0).mpr
    push_cast
    linarith only [Real.pi_lt_d20, hslo]
  exact ⟨hl.trans_le lo, by linarith only [hi, hu]⟩

theorem haagerupGamma_pos : 0 < haagerupGamma := by linarith [haagerupGamma_bounds.1]

theorem haagerupConstant_bounds :
    (1.4045758 : ℝ) < haagerupConstant ∧ haagerupConstant < 1.4045760 := by
  unfold haagerupConstant
  rw [← one_div]
  constructor
  · apply (lt_div_iff₀ haagerupGamma_pos).mpr
    linarith [haagerupGamma_bounds.2]
  · apply (div_lt_iff₀ haagerupGamma_pos).mpr
    linarith [haagerupGamma_bounds.1]

end Grothendieck
