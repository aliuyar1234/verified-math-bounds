import Dobrowolski.PrimeCountingBounds

namespace Dobrowolski.PrimeCounting

open Real

/-- Prime indices start at one, as in the determinant profiles. -/
noncomputable def primeAt (i : ℕ) := Nat.nth Nat.Prime (i-1)

theorem index_le_prime {i : ℕ} (hi : 0 < i) : i ≤ primeAt i := by
  have := Nat.add_two_le_nth_prime (i-1)
  unfold primeAt
  omega

theorem count_at_prime {i : ℕ} (hi : 0 < i) : Nat.primeCounting (primeAt i) = i := by
  rw [Nat.primeCounting, Nat.primeCounting',primeAt,Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
  omega

theorem prime_le_of_count {x : ℝ} (hx : 0 ≤ x) {i : ℕ} (hi : 0 < i)
    (h : i ≤ Nat.primeCounting ⌊x⌋₊) : (primeAt i : ℝ) ≤ x := by
  have h' : i-1 < Nat.count Nat.Prime (⌊x⌋₊+1) := by change i ≤ Nat.count Nat.Prime _ at h; omega
  exact (by exact_mod_cast Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count h') : (primeAt i:ℝ) ≤ ⌊x⌋₊).trans
    (Nat.floor_le hx)

theorem index_lower {i : ℕ} (hi : 0 < i) (hp : 100000 ≤ primeAt i) :
    (i:ℝ)*log i/(1247/1000) ≤ primeAt i := by
  have h := (primeCounting_bounds (by exact_mod_cast hp : (100000:ℝ) ≤ primeAt i)).2
  rw [Nat.floor_natCast,count_at_prime hi] at h
  have hl : 0 < log (primeAt i) := log_pos (by exact_mod_cast (show 1 < primeAt i by omega))
  have hl' := log_le_log (by exact_mod_cast hi : 0 < (i:ℝ)) (by exact_mod_cast index_le_prime hi : (i:ℝ) ≤ primeAt i)
  rw [le_div_iff₀ hl] at h
  rw [div_le_iff₀ (by norm_num)]
  linarith only [h,mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α := ℝ) i)]

private theorem log_9000 : (9:ℝ) ≤ log 9000 := by
  rw [show (9000:ℝ)=3^2*10^3 by norm_num,log_mul (by positivity) (by positivity),log_pow,log_pow,log_ten_eq]
  norm_num only [Nat.cast_ofNat]
  linarith [log_three_gt_d9,log_two_gt_d9,log_five_gt_d9]

/-- Inverting the lower prime-counting barrier. This starts below the
finite sieve's last prime. -/
theorem index_upper {i : ℕ} (hi : 9000 ≤ i) :
    (primeAt i:ℝ) ≤ (11/10:ℝ)*i*(log i+log (log i)-65/100) := by
  let z := log i
  let A := z+log z-65/100
  let X := (11/10:ℝ)*i*A
  have hi' : (9000:ℝ) ≤ i := by exact_mod_cast hi
  have hi0 : 0 < (i:ℝ) := by linarith
  have hz : 9 ≤ z := log_9000.trans (log_le_log (by norm_num) hi')
  have hz0 : 0 < z := by linarith
  have h9 : log 9 = 2*log 3 := by rw [show (9:ℝ)=3^2 by norm_num,log_pow]; norm_num
  have hlogz : 21/10 ≤ log z := by linarith [log_le_log (by norm_num : (0:ℝ)<9) hz,log_three_gt_d9]
  have hA : 104/10 ≤ A := by dsimp [A]; linarith
  have hX : 100000 ≤ X := by
    dsimp [X]
    nlinarith only [hA,hi',mul_nonneg (sub_nonneg.mpr hA) hi0.le]
  have hiA : 0 < A := by linarith
  have hside := log_le_sub_one_of_pos (div_pos hz0 (by norm_num : (0:ℝ)<9))
  rw [log_div hz0.ne' (by norm_num)] at hside
  have hlogA : log A ≤ log z + 1/5 := by
    have hu := log_le_sub_one_of_pos (div_pos hiA hz0)
    rw [log_div hiA.ne' hz0.ne'] at hu
    have Hv : A/z ≤ 6/5 := (div_le_iff₀ hz0).mpr (by dsimp [A]; linarith [log_three_lt_d9])
    linarith
  have hlogX : log X ≤ z+log z+3/10 := by
    have h := log_le_sub_one_of_pos (by norm_num : 0 < (11/10:ℝ))
    rw [show X = 11/10*(i:ℝ)*A by rfl,log_mul (by positivity) hiA.ne',log_mul (by norm_num) hi0.ne']
    change _ + z + _ ≤ _
    linarith
  have hlX : 11 ≤ log X := by
    have h₀ : log (100000:ℝ) = 5*log 10 := by rw [show (100000:ℝ)=10^5 by norm_num,log_pow]; norm_num
    linarith [log_le_log (by norm_num : (0:ℝ)<100000) hX,log_ten_eq,log_two_gt_d9,log_five_gt_d9]
  have hl0 : 0 < log X := by linarith
  have hden : 0 < 1+1/log X := by positivity
  have he : log X/(1+1/log X) = log X-1+1/(log X+1) := by field_simp; ring
  have hg : log X/(1+1/log X) ≤ 918/1000*(11/10)*A := by
    rw [he]
    have hu : 1/(log X+1) ≤ 1/12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [A]
    linarith
  rw [div_le_iff₀ hden] at hg
  have H := mul_le_mul_of_nonneg_left hg hi0.le
  have hn : (i:ℝ) ≤ 918/1000*X*(1+1/log X)/log X := by
    rw [le_div_iff₀ hl0]
    dsimp only [X]
    convert H using 1; ring
  apply prime_le_of_count (x := X) (by linarith) (by omega)
  exact_mod_cast hn.trans (primeCounting_bounds hX).1

end Dobrowolski.PrimeCounting
