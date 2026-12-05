import Dobrowolski.PrimeTheta
import Dobrowolski.Certificates.Bridge

namespace Dobrowolski.PrimeBands

open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)

/-- Primes in a zero-weight band may be added to the modulus-30 lower
bound without double counting. -/
theorem factorial_gain (n : ℕ) (ps : Finset ℕ)
    (hp : ∀ p ∈ ps, p.Prime ∧ p ≤ n ∧ factorialWeight (n/p) = 0) :
    factorialCombination n + (∑ p ∈ ps, log p) ≤ Chebyshev.psi n := by
  classical
  have he : ∑ p ∈ ps, log p = ∑ i ∈ Ioc 0 n, (if i ∈ ps then vonMangoldt i else 0) := by
    rw [← sum_filter]
    have hn : (Ioc 0 n).filter (· ∈ ps) = ps := by
      ext p
      simp only [mem_filter,mem_Ioc]
      exact ⟨And.right,fun h => ⟨⟨(hp p h).1.pos,(hp p h).2.1⟩,h⟩⟩
    rw [hn]
    exact sum_congr rfl fun p h => (vonMangoldt_apply_prime (hp p h).1).symm
  rw [factorialCombination_weights,he,← sum_add_distrib]
  simp only [Chebyshev.psi,Nat.floor_natCast]
  apply sum_le_sum
  intro i _
  by_cases h : i ∈ ps
  · simp [h,(hp i h).2.2]
  · rcases factorialWeight_zero_or_one (n/i) with hw | hw <;> simp [h,hw]

private theorem uniform_loss {x : ℝ} (hx : 65536 ≤ x) :
    5*(1+log x)+(Chebyshev.psi x-Chebyshev.theta x) ≤ 15/4*sqrt x := by
  have hx0 : 0 < x := by linarith
  let t := x^(1/4:ℝ)
  have ht0 : 0 < t := rpow_pos_of_pos hx0 _
  have ht4 : t^4=x := by
    change (x^(1/4:ℝ))^4 = x
    rw [← rpow_natCast,← rpow_mul hx0.le]
    norm_num
  have ht : 16 ≤ t := by
    by_contra! h
    linarith only [pow_lt_pow_left₀ h ht0.le (by decide : (4:ℕ) ≠ 0),ht4,hx]
  have h16 : log 16 ≤ 14/5 := by
    rw [show (16:ℝ)=2^4 by norm_num,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log_two_lt_d9]
  have hex : exp 1 ≤ (16:ℝ) := by linarith [exp_one_lt_three]
  have htlog := log_div_self_antitoneOn hex (hex.trans ht) ht
  change log t/t ≤ log 16/16 at htlog
  have hlog : log x ≤ 7/10*t := by
    rw [← ht4, log_pow]
    have h := (div_le_div_iff₀ ht0 (by norm_num : (0:ℝ)<16)).mp htlog
    norm_num only [Nat.cast_ofNat]
    nlinarith only [h, mul_nonneg ht0.le (sub_nonneg.mpr h16)]
  have hsquare : x^(1/2:ℝ) = t^2 := by
    dsimp [t]
    rw [← rpow_natCast,← rpow_mul hx0.le]
    norm_num
  have hsix : 2 ≤ x^(1/6:ℝ) := by
    rw [one_div,le_rpow_inv_iff_of_pos (by norm_num) hx0.le (by norm_num)]
    norm_num
    linarith
  have hthree : x^(1/3:ℝ) ≤ t^2/2 := by
    have h := mul_le_mul_of_nonneg_left hsix (rpow_nonneg hx0.le (1/3:ℝ))
    rw [← rpow_add hx0, show (1/3:ℝ)+1/6=1/2 by norm_num, hsquare] at h
    linarith
  have hpp := psi_sub_theta_quarter (x := x) (by linarith)
  change _ ≤ log 4*(x^(1/2:ℝ)+x^(1/3:ℝ)) + 2*log x*t at hpp
  rw [hsquare] at hpp
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have h4' : log 4 ≤ (1387:ℝ)/1000 := by rw [log_four_eq]; linarith [log_two_lt_d9]
  rw [sqrt_eq_rpow, hsquare]
  nlinarith only [hpp,ht,hlog,mul_le_mul_of_nonneg_left hthree h4,
    mul_le_mul_of_nonneg_right h4' (sq_nonneg t),mul_nonneg ht0.le (sub_nonneg.mpr hlog),
    mul_nonneg ht0.le (sub_nonneg.mpr ht)]

private theorem theta_upper {x : ℝ} (hx : 100000 ≤ x) : Chebyshev.theta x ≤ 1109/1000*x := by
  have hx0 : 0 ≤ x := by linarith
  have hr : 316 ≤ sqrt x := by nlinarith [sq_sqrt hx0,sqrt_nonneg x]
  have hbase : log 100000 ≤ 1152/100 := by
    rw [show (100000:ℝ) = 10^5 by norm_num, log_pow,log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith [log_two_lt_d9,log_five_lt_d9]
  have he : exp 2 ≤ (100000:ℝ) := by
    rw [show (2:ℝ) = (2:ℕ)*1 by norm_num, exp_nat_mul]
    linarith [pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 2]
  have h := log_div_sqrt_antitoneOn he (he.trans hx) hx
  change log x/sqrt x ≤ log 100000/sqrt 100000 at h
  have hr0 : (316:ℝ) ≤ sqrt 100000 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 100000),sqrt_nonneg (100000:ℝ)]
  have hratio : log x/sqrt x ≤ 1152/31600 := h.trans (by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith)
  have hl := (div_le_iff₀ (by linarith : 0 < sqrt x)).mp hratio
  have hs := pow_le_pow_left₀ (show 0 ≤ 1+log x by linarith [log_nonneg (by linarith : 1 ≤ x)])
    (by linarith : 1+log x ≤ (1252/31600)*sqrt x) 2
  have hh := (Chebyshev.theta_le_psi x).trans (chebyshevPsi_upper (by linarith : 1 ≤ x))
  have hm := mul_le_mul_of_nonneg_right chebyshevSlope_bounds.2.le hx0
  nlinarith only [hh,hm,hs,sq_sqrt hx0,hx]

structure Band where
  low : ℕ
  high : ℕ
  left : ℕ
  right : ℕ
  denominator : ℕ

def InBand (b : Band) (p : ℕ) : Prop :=
  p.Prime ∧ 8192 ≤ p ∧ b.left*p ≤ b.low ∧ b.high < b.right*p

def check (b : Band) (prev : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => decide (prev < p ∧ 8192 ≤ p ∧ b.left*p ≤ b.low ∧ b.high < b.right*p) &&
      Certificates.primeTest p && check b p ps

private theorem check_sound {b : Band} {lo : ℕ} {l : List ℕ} (h : check b lo l = true) :
    l.Nodup ∧ ∀ p ∈ l, InBand b p ∧ lo < p := by
  induction l generalizing lo with
  | nil => simp
  | cons p l ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
    obtain ⟨hd,hall⟩ := ih h₃
    refine ⟨List.nodup_cons.mpr ⟨fun hp => (hall p hp).2.false,hd⟩, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨⟨Certificates.primeTest_sound h₂,h₁.2⟩,h₁.1⟩
    · exact ⟨(hall q hq).1,h₁.1.trans (hall q hq).2⟩

def Applies (b : Band) : Prop :=
  (b.left=6 ∧ b.right=7 ∧ b.denominator=1000 ∧ 100000 ≤ b.low) ∨
  (b.left=15 ∧ b.right=17 ∧ b.denominator=3000 ∧ 400000 ≤ b.low)
instance (b : Band) : Decidable (Applies b) := by unfold Applies; infer_instance

theorem band_lower (b : Band) (l : List ℕ) (valid : Applies b) (h : check b 0 l = true)
    (hlen : b.high ≤ l.length*b.denominator) {x : ℝ} (hl : (b.low:ℝ) ≤ x)
    (hu : x ≤ b.high) : (918:ℝ)/1000*x ≤ Chebyshev.theta x := by
  obtain ⟨hnd,hall⟩ := check_sound h
  let s := l.toFinset
  have hh (p : ℕ) (hp : p ∈ s) : InBand b p := (hall _ (List.mem_toFinset.mp hp)).1
  have hz : 100000 ≤ x := by
    rcases valid with v | v
    · exact (show (100000:ℝ) ≤ b.low by exact_mod_cast v.2.2.2).trans hl
    · have h : (400000:ℝ) ≤ b.low := by exact_mod_cast v.2.2.2
      linarith
  have hpsi := factorial_gain ⌊x⌋₊ s (by
    intro p hp
    obtain ⟨hpr,h8,hleft,hright⟩ := hh p hp
    have hn : b.left*p ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr
      ((by exact_mod_cast hleft : ((b.left*p:ℕ):ℝ) ≤ b.low).trans hl)
    have hN : ⌊x⌋₊ < b.right*p := Nat.floor_lt' (by
      rcases valid with v | v <;> rw [v.2.1] <;> omega) |>.mpr
      (hu.trans_lt (by exact_mod_cast hright))
    have hj := (Nat.le_div_iff_mul_le hpr.pos).mpr hn
    have hk := (Nat.div_lt_iff_lt_mul hpr.pos).mpr hN
    rcases valid with v | v
    · rw [v.1] at hj
      rw [v.2.1] at hk
      rw [v.1] at hn
      refine ⟨hpr,by omega,?_⟩
      rw [show ⌊x⌋₊/p = 6 by omega]
      decide
    · rw [v.1] at hj hn
      rw [v.2.1] at hk
      refine ⟨hpr,by omega,?_⟩
      have h' : ⌊x⌋₊/p=15 ∨ ⌊x⌋₊/p=16 := by omega
      rcases h' with h' | h' <;> rw [h'] <;> decide)
  rw [← Chebyshev.psi_eq_psi_coe_floor] at hpsi
  have hlog (p : ℕ) (hp : p ∈ s) : (9:ℝ) ≤ log p := by
    have left := (hh p hp).2.1
    have h := log_le_log (by norm_num : (0:ℝ)<2^13) (show (2:ℝ)^13 ≤ p by exact_mod_cast left)
    rw [log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [log_two_gt_d9]
  have hmass := sum_le_sum hlog
  simp only [sum_const,nsmul_eq_mul] at hmass
  have hc : s.card = l.length := List.toFinset_card_of_nodup hnd
  rw [hc] at hmass
  have hg := uniform_loss (by linarith : 65536 ≤ x)
  have he := (abs_le.mp (factorialCombination_error (by linarith : 30 ≤ x))).1
  have hslope := mul_le_mul_of_nonneg_right chebyshevSlope_bounds.1.le (by linarith : 0 ≤ x)
  have hlen' : (b.high:ℝ) ≤ (l.length:ℝ)*b.denominator := by exact_mod_cast hlen
  have hsq := sq_sqrt (by linarith : 0 ≤ x)
  rcases valid with v | v
  · rw [v.2.2.1] at hlen'
    have hroot : 316 ≤ sqrt x := by nlinarith [sqrt_nonneg x]
    have hsc : 316*sqrt x ≤ x := by nlinarith [mul_nonneg (sqrt_nonneg x) (sub_nonneg.mpr hroot)]
    norm_num only [Nat.cast_ofNat] at hlen'
    linarith only [hpsi,he,hg,hmass,hlen',hu,hslope,hsc,hz]
  · rw [v.2.2.1] at hlen'
    have h400 : (400000:ℝ) ≤ b.low := by exact_mod_cast v.2.2.2
    have hroot : 632 ≤ sqrt x := by nlinarith [sqrt_nonneg x]
    have hsc : 632*sqrt x ≤ x := by nlinarith [mul_nonneg (sqrt_nonneg x) (sub_nonneg.mpr hroot)]
    norm_num only [Nat.cast_ofNat] at hlen'
    linarith only [hpsi,he,hg,hmass,hlen',hu,hslope,hsc,hz]

theorem theta_upper_all {x : ℝ} (hx : 100000 ≤ x) : Chebyshev.theta x ≤ 1109/1000*x :=
  theta_upper hx

end Dobrowolski.PrimeBands
