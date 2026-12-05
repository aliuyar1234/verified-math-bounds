import Dobrowolski.PrimeIndices
import Dobrowolski.PrimeIndexData

namespace Dobrowolski.PrimeCounting

open Real

private theorem binary_envelope {a b : ℕ} (h : b ≤ a) (hb : 0 < b) :
    (binaryLog a b:ℝ)*log 2 ≤ 4*log ((a:ℝ)/b) ∧
    4*log ((a:ℝ)/b) ≤ (binaryLog a b+1)*log 2 := by
  have ha := hb.trans_le h
  have hc : 0 < a^4/b^4 := Nat.div_pos (Nat.pow_le_pow_left h _) (by positivity)
  have h₁ := Nat.mul_le_of_le_div _ _ _ (Nat.log2_self_le hc.ne')
  have h₂ := (Nat.div_lt_iff_lt_mul (by positivity : 0 < b^4)).mp (Nat.lt_log2_self (n := a^4/b^4))
  change 2^binaryLog a b*b^4 ≤ a^4 at h₁
  change a^4 < 2^(binaryLog a b+1)*b^4 at h₂
  have l : (2:ℝ)^binaryLog a b*(b:ℝ)^4 ≤ (a:ℝ)^4 := by exact_mod_cast h₁
  have u : (a:ℝ)^4 ≤ 2^(binaryLog a b+1)*(b:ℝ)^4 := by exact_mod_cast h₂.le
  have lo := log_le_log (by positivity) l
  have hi := log_le_log (by positivity) u
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at lo
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at hi
  rw [log_div (by positivity) (by positivity)]
  push_cast at lo hi
  exact ⟨by linarith,by linarith⟩

private theorem small_index {i p : ℕ} (hi : 0 < i) (h : indexTest i p = true) :
    (i:ℝ)*log i/(1247/1000) ≤ p ∧ (100 ≤ i →
      (p:ℝ) ≤ (11/10:ℝ)*i*(log i+log (log i)-65/100)) := by
  let j := binaryLog i 1
  let v := binaryLog (693*j) 4000
  change decide (i*694*(j+1) ≤ 4988*p ∧ (100 ≤ i → 40000*p+11*i*2600 ≤ 11*i*(693*(j+v))))=true at h
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
  have ⟨hL,hU⟩ := binary_envelope (a := i) (b := 1) hi (by decide)
  simp only [Nat.cast_one,div_one] at hL hU
  change (j:ℝ)*log 2 ≤ 4*log i at hL
  change 4*log i ≤ ((j:ℝ)+1)*log 2 at hU
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hlow : (693:ℝ)*j ≤ 4000*log i := by
    linarith only [hL,mul_le_mul_of_nonneg_left (le_of_lt log_two_gt_d9) hj,hj]
  have hu : 4000*log i ≤ 694*((j:ℝ)+1) := by
    linarith only [hU,mul_le_mul_of_nonneg_left (le_of_lt log_two_lt_d9) (by positivity : 0 ≤ (j:ℝ)+1),hj]
  constructor
  · have hc : (i:ℝ)*694*((j:ℝ)+1) ≤ 4988*(p:ℝ) := by exact_mod_cast h₁
    rw [div_le_iff₀ (by norm_num)]
    linarith only [hc,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) i)]
  · intro h100
    have hj₀ : 4000 ≤ 693*j := by
      have hh : 2^6 ≤ i^4/1^4 := by
        simp only [one_pow,Nat.div_one]
        exact le_trans (by decide : 2^6 ≤ 100^4) (Nat.pow_le_pow_left h100 _)
      have hh' : 6 ≤ j := Nat.le_log2 (by positivity) |>.mpr hh
      omega
    obtain ⟨hv,_⟩ := binary_envelope hj₀ (by decide)
    change (v:ℝ)*log 2 ≤ 4*log (((693*j:ℕ):ℝ)/4000) at hv
    push_cast at hv
    have hjpos : 0 < (693:ℝ)*j/4000 := by
      have hh : (4000:ℝ) ≤ 693*(j:ℝ) := by exact_mod_cast hj₀
      linarith
    have hh := log_le_log hjpos (show 693*(j:ℝ)/4000 ≤ log i by linarith)
    have hV : 693*(v:ℝ) ≤ 4000*log (log i) := by
      linarith only [hh,hv,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) v),
        Nat.cast_nonneg (α := ℝ) v]
    have hc : 40000*(p:ℝ)+11*(i:ℝ)*2600 ≤ 11*(i:ℝ)*(693*((j:ℝ)+v)) := by exact_mod_cast h₂ h100
    nlinarith only [hc,mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) i),
      mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg (α := ℝ) i)]

/-- The lower estimate holds for every positive prime index. -/
theorem prime_index_lower {i : ℕ} (hi : 0 < i) :
    (i:ℝ)*log i/(1247/1000) ≤ primeAt i := by
  by_cases hp : 100000 ≤ primeAt i
  · exact index_lower hi hp
  · have hh := finite_index_test (Nat.prime_nth_prime (i-1)) (le_of_not_ge hp)
    change indexTest (Nat.primeCounting (primeAt i)) (primeAt i) = true at hh
    rw [count_at_prime hi] at hh
    exact (small_index hi hh).1

/-- The upper estimate holds for every prime index from one hundred on. -/
theorem prime_index_upper {i : ℕ} (hi : 100 ≤ i) :
    (primeAt i:ℝ) ≤ (11/10:ℝ)*i*(log i+log (log i)-65/100) := by
  by_cases h : 9000 ≤ i
  · exact index_upper h
  have hi0 : 0 < i := by omega
  have hn : i ≤ Nat.primeCounting ⌊(100000:ℝ)⌋₊ := by rw [show ⌊(100000:ℝ)⌋₊=100000 by norm_num,primeCounting_at_cutoff]; omega
  have hp := prime_le_of_count (by norm_num : (0:ℝ) ≤ 100000) hi0 hn
  have hh := finite_index_test (Nat.prime_nth_prime (i-1)) (by exact_mod_cast hp : primeAt i ≤ 100000)
  change indexTest (Nat.primeCounting (primeAt i)) (primeAt i) = true at hh
  rw [count_at_prime hi0] at hh
  exact (small_index hi0 hh).2 hi

end Dobrowolski.PrimeCounting
