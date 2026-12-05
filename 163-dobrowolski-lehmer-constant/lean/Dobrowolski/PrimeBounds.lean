import Dobrowolski.Primes
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

namespace Dobrowolski

open Finset Real

private noncomputable def logPrimitive (x : ℝ) : ℝ := x*log x-x

private theorem logPrimitive_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)*log x ≤ logPrimitive y-logPrimitive x ∧
    logPrimitive y-logPrimitive x ≤ (y-x)*log y := by
  have a := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have b := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne'] at a
  rw [log_div hy.ne' hx.ne'] at b
  have a' : (log x-log y+1)*y ≤ x := (le_div_iff₀ hy).mp (by linarith)
  have b' : (log y-log x+1)*x ≤ y := (le_div_iff₀ hx).mp (by linarith)
  unfold logPrimitive
  constructor <;> linarith

private theorem log_factorial_primitive (n : ℕ) (hn : 0 < n) :
    logPrimitive n+1 ≤ log (n.factorial : ℝ) ∧
    log (n.factorial : ℝ) ≤ logPrimitive n+1+log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [logPrimitive]
  | succ n hn ih =>
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hs := logPrimitive_step hn' (show (0:ℝ) < n+1 by positivity)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity) (by positivity)]
    constructor <;> linarith [hs.1,hs.2,ih.1,ih.2]

/-- A floor can be applied before the factorial without an error larger
than one plus the logarithm of the original real argument. -/
theorem log_floor_factorial_error {x : ℝ} (hx : 1 ≤ x) :
    |log (⌊x⌋₊.factorial : ℝ) - logPrimitive x| ≤ 1+log x := by
  have hn : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff _).mpr hx
  have hn' : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have hnx := Nat.floor_le (by linarith : 0 ≤ x)
  have hxn := Nat.lt_floor_add_one x
  have lh := log_factorial_primitive _ hn
  have hs := logPrimitive_step (show (0:ℝ) < ⌊x⌋₊ by linarith) (show 0 < x by linarith)
  have hlog := log_le_log (by linarith : (0:ℝ) < ⌊x⌋₊) hnx
  have hlo := mul_nonneg (sub_nonneg.mpr hnx) (log_nonneg hn')
  have hup : (x-⌊x⌋₊)*log x ≤ 1*log x :=
    mul_le_mul_of_nonneg_right (by linarith) (log_nonneg hx)
  rw [abs_le]
  constructor <;> linarith [lh.1,lh.2,hs.1,hs.2]

/-- The linear coefficient in the modulus-30 factorial estimate. -/
noncomputable def chebyshevSlope : ℝ := log 2/2 + log 3/3 + log 5/5 - log 30/30

private theorem primitive_combination {x : ℝ} (hx : 0 < x) :
    logPrimitive x - logPrimitive (x/2) - logPrimitive (x/3) - logPrimitive (x/5) +
      logPrimitive (x/30) = chebyshevSlope*x := by
  simp only [logPrimitive, chebyshevSlope, log_div hx.ne' (by norm_num : (2:ℝ) ≠ 0),
    log_div hx.ne' (by norm_num : (3:ℝ) ≠ 0), log_div hx.ne' (by norm_num : (5:ℝ) ≠ 0),
    log_div hx.ne' (by norm_num : (30:ℝ) ≠ 0)]
  ring

theorem factorialCombination_error {x : ℝ} (hx : 30 ≤ x) :
    |factorialCombination ⌊x⌋₊-chebyshevSlope*x| ≤ 5*(1+log x) := by
  have hb (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ 30) :
      |log ((⌊x⌋₊/k).factorial : ℝ)-logPrimitive (x/k)| ≤ 1+log x := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hle' : (k:ℝ) ≤ 30 := by exact_mod_cast hle
    have h1 : (1:ℝ) ≤ x/k := (le_div_iff₀ (by linarith)).mpr (by linarith)
    rw [← Nat.floor_div_natCast]
    exact (log_floor_factorial_error h1).trans
      (by gcongr; exact div_le_self (by linarith) hk')
  have h1 := abs_le.mp (log_floor_factorial_error (show 1 ≤ x by linarith))
  have h2 := abs_le.mp (hb 2 (by decide) (by decide))
  have h3 := abs_le.mp (hb 3 (by decide) (by decide))
  have h5 := abs_le.mp (hb 5 (by decide) (by decide))
  have h30 := abs_le.mp (hb 30 (by decide) (by decide))
  norm_num only [Nat.cast_ofNat] at h2 h3 h5 h30
  rw [← primitive_combination (by linarith : 0 < x), factorialCombination, abs_le]
  constructor <;> linarith

/-- Two recursive Chebyshev inequalities valid for every real argument above 30. -/
theorem chebyshevPsi_mod30 {x : ℝ} (hx : 30 ≤ x) :
    chebyshevSlope*x-5*(1+log x) ≤ Chebyshev.psi x ∧
    Chebyshev.psi x ≤ Chebyshev.psi (x/6)+chebyshevSlope*x+5*(1+log x) := by
  have h := factorialCombination_sandwich ⌊x⌋₊
  have he := abs_le.mp (factorialCombination_error hx)
  rw [Chebyshev.psi_eq_psi_coe_floor x, Chebyshev.psi_eq_psi_coe_floor (x/6)]
  rw [← Nat.floor_div_natCast (n := 6)] at h
  norm_num only [Nat.cast_ofNat] at h
  constructor <;> linarith [h.1,h.2,he.1,he.2]

theorem chebyshevSlope_pos : 0 < chebyshevSlope := by
  rw [chebyshevSlope, show (30:ℝ) = 2*3*5 by norm_num,
    log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
  linarith [log_pos (by norm_num : (1:ℝ) < 2), log_pos (by norm_num : (1:ℝ) < 3),
    log_pos (by norm_num : (1:ℝ) < 5)]

private theorem log_six_gt : (5:ℝ)/3 < log 6 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h3 := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)).2 he
  rw [show (6:ℝ) = 2*3 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9]

theorem chebyshevSlope_bounds : (92129:ℝ)/100000 < chebyshevSlope ∧
    chebyshevSlope < (92130:ℝ)/100000 := by
  rw [chebyshevSlope, show (30:ℝ) = 2*3*5 by norm_num,
    log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9,
    Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private theorem psi_small : Chebyshev.psi 36 ≤ 44 := by
  have h := Chebyshev.psi_le_primeCounting_mul_log 36
  have hprime : Nat.primeCounting 36 = 11 := by decide +kernel
  rw [hprime] at h
  have hlog : Real.log 36 ≤ 4 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).2
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num, Real.exp_nat_mul]
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2)
      (show (5:ℝ)/2 ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 4
    norm_num at this ⊢
    linarith
  norm_num only [Nat.cast_ofNat] at h
  linarith

private theorem psi_integer_upper (n : ℕ) :
    Chebyshev.psi n ≤ 6/5*chebyshevSlope*n + 2*(1+log n)^2 + 20 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 36
    · have hs : 0 ≤ 6/5*chebyshevSlope*(n:ℝ) := by have := chebyshevSlope_pos; positivity
      by_cases h12 : n ≤ 12
      · have hsmall := Chebyshev.psi_mono (show (n:ℝ) ≤ 12 by exact_mod_cast h12)
        have h := Chebyshev.psi_le_primeCounting_mul_log 12
        rw [show Nat.primeCounting 12 = 5 by decide +kernel] at h
        have hlog : log 12 ≤ 4 := by
          have h := log_le_log (by norm_num : (0:ℝ)<12) (by norm_num : (12:ℝ) ≤ 2^4)
          rw [log_pow] at h
          norm_num only [Nat.cast_ofNat] at h
          linarith [log_two_lt_d9]
        norm_num only [Nat.cast_ofNat] at h
        linarith [sq_nonneg (1+log (n:ℝ))]
      · have hsmall := Chebyshev.psi_mono (show (n:ℝ) ≤ 36 by exact_mod_cast hn.le)
        have hn' : 13 ≤ (n:ℝ) := by exact_mod_cast (show 13 ≤ n by omega)
        have hlog := log_le_log (by norm_num : (0:ℝ)<2^3) (by linarith : (2:ℝ)^3 ≤ n)
        rw [log_pow] at hlog
        norm_num only [Nat.cast_ofNat] at hlog
        have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3)
          (by linarith [log_two_gt_d9] : 3 ≤ 1+log (n:ℝ)) 2
        have hmain := mul_le_mul_of_nonneg_right chebyshevSlope_bounds.1.le
          (by positivity : 0 ≤ (n:ℝ))
        nlinarith only [psi_small,hsmall,h2,hmain,hn']
    · have hn' : 36 ≤ (n:ℝ) := by exact_mod_cast Nat.le_of_not_gt hn
      have hq : 1 ≤ n/6 := by omega
      have hq' : (1:ℝ) ≤ (n/6 : ℕ) := by exact_mod_cast hq
      have hdiv : ((n/6:ℕ):ℝ) ≤ n/6 := by
        rw [← Nat.floor_div_eq_div (K := ℝ)]
        exact Nat.floor_le (by positivity)
      have hrec := (chebyshevPsi_mod30 (x := n) (by linarith)).2
      rw [Chebyshev.psi_eq_psi_coe_floor ((n:ℝ)/6), show ⌊(n:ℝ)/6⌋₊ = n/6 from Nat.floor_div_eq_div n 6] at hrec
      have hi := ih (n/6) (by omega)
      have hl := log_le_log (by linarith : (0:ℝ) < (n/6 : ℕ)) hdiv
      rw [log_div (by linarith) (by norm_num)] at hl
      have hm := Real.log_le_log (by norm_num : (0:ℝ) < 36) hn'
      rw [show (36:ℝ) = 6^2 by norm_num, Real.log_pow] at hm
      norm_num only [Nat.cast_ofNat] at hm
      have hqlog := Real.log_nonneg hq'
      have hs := chebyshevSlope_pos
      have hmain := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 6/5*chebyshevSlope by positivity)
      have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 1+log ((n/6:ℕ):ℝ))
        (by linarith : 1+log ((n/6:ℕ):ℝ) ≤ 1+log (n:ℝ)-log 6) 2
      have hg := mul_nonneg (sub_nonneg.mpr (le_of_lt log_six_gt))
        (show 0 ≤ 2+2*log (n:ℝ)-log 6 by linarith [log_six_gt])
      nlinarith only [hmain,hsq,hi,hrec,hg,hm,log_six_gt]

/-- Iterating the real factorial bound gives an elementary, explicit upper
estimate with no remaining recursive Chebyshev term. -/
theorem chebyshevPsi_upper {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ 6/5*chebyshevSlope*x + 2*(1+log x)^2 + 20 := by
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  have hn := (Nat.one_le_floor_iff _).mpr hx
  have hn' : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have hnx := Nat.floor_le (by linarith : 0 ≤ x)
  apply (psi_integer_upper _).trans
  gcongr
  · have := chebyshevSlope_pos; positivity

/-- Separate squares and cubes from the rest of the prime powers. -/
theorem psi_sub_theta_quarter {x : ℝ} (hx : 8 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤
      log 4*(x^(1/2:ℝ)+x^(1/3:ℝ)) + 2*log x*x^(1/4:ℝ) := by
  let n := ⌊log x/log 2⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hn : 3 ≤ n := by
    apply (Nat.le_floor_iff' (by decide : (3:ℕ) ≠ 0)).2
    rw [le_div_iff₀ h2]
    have := Real.log_le_log (by norm_num : (0:ℝ) < 2^3) (show (2:ℝ)^3 ≤ x by linarith)
    simpa only [Real.log_pow, Nat.cast_ofNat] using this
  have hset : Icc 2 n = insert 2 (insert 3 (Icc 4 n)) := by ext i; simp; omega
  rw [Chebyshev.psi_eq_theta_add_sum_theta (by linarith : 2 ≤ x), add_sub_cancel_left]
  change ∑ i ∈ Icc 2 n, Chebyshev.theta (x^(1/(i:ℝ))) ≤ _
  rw [hset, sum_insert (by simp), sum_insert (by simp)]
  have hsum : ∑ i ∈ Icc 4 n, Chebyshev.theta (x^(1/(i:ℝ))) ≤
      (log x/log 2)*(log 4*x^(1/4:ℝ)) := by
    calc _ ≤ ∑ _ ∈ Icc 4 n, log 4*x^(1/4:ℝ) := by
               apply sum_le_sum
               intro i hi
               apply (Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 _)).trans
               apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
               apply Real.rpow_le_rpow_of_exponent_le hx1
               apply one_div_le_one_div_of_le (by norm_num)
               exact_mod_cast (Finset.mem_Icc.mp hi).1
         _ ≤ _ := by
               rw [sum_const, nsmul_eq_mul]
               apply mul_le_mul_of_nonneg_right _ (by positivity)
               have hc : (Icc 4 n).card ≤ n := by rw [Nat.card_Icc]; omega
               exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (div_nonneg (log_nonneg hx1) h2.le))
  have hs := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 (1/2:ℝ))
  have hc := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 (1/3:ℝ))
  norm_num only [Nat.cast_ofNat] at *
  have he : log x/log 2*(log 4*x^(1/4:ℝ)) = 2*log x*x^(1/4:ℝ) := by
    rw [log_four_eq]; field_simp
  rw [he] at hsum
  linarith

end Dobrowolski
