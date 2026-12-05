import Dobrowolski.PrimeIndexBounds
import Dobrowolski.PrimePrefixCalculus

namespace Dobrowolski.PrimeCounting

open Finset Real

noncomputable def prefixWeight (s : ℕ) := ∑ i ∈ Icc 1 s, (primeAt i:ℝ)
noncomputable def prefixLog (s : ℕ) := ∑ i ∈ Icc 1 s, log (primeAt i:ℝ)

private theorem lo_sum {s : ℕ} (hs : 100 ≤ s) :
    let V := log (s:ℝ)
    s*(V+log V-1-log (1247/1000)-2/V)-sqrt s*log V ≤ prefixLog s := by
  classical
  let V := log (s:ℝ)
  let c := log (1247/1000)
  let S := Icc 1 s
  have hs₀ : 0 < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hc : 0 ≤ c := log_nonneg (by norm_num)
  have hV : 1 ≤ V := (Real.le_log_iff_exp_le hs₀).mpr (by
    have hh : (100:ℝ) ≤ s := by exact_mod_cast hs
    linarith [Real.exp_one_lt_three])
  have hV₀ : 0 < V := by linarith
  have hLV : 0 ≤ log V := log_nonneg hV
  let small (i : ℕ) := (i:ℝ)<sqrt s
  let loss (i : ℕ) := if small i then log V else 0
  have hp (i : ℕ) (hi : i ∈ S) :
      log i + (log V-c) - (2/V)*(V-log i) - loss i ≤ log (primeAt i) := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have h₀ : 0 < (i:ℝ) := by exact_mod_cast hl
    have hiV : log i ≤ V := log_le_log h₀ (by exact_mod_cast hu)
    have hcut : 0 ≤ (2/V)*(V-log i) := mul_nonneg (by positivity) (sub_nonneg.mpr hiV)
    by_cases h : small i
    · have hpi := log_le_log h₀ (by exact_mod_cast index_le_prime hl : (i:ℝ) ≤ primeAt i)
      simp only [loss,ite_eq_left h]
      linarith
    · have hv' : sqrt s ≤ (i:ℝ) := le_of_not_gt h
      have hh := log_le_log (sqrt_pos.mpr hs₀) hv'
      rw [log_sqrt hs₀.le] at hh
      have hu₀ : 0 < log i := by change V/2 ≤ _ at hh; linarith
      have hl' := log_le_log (by positivity : 0 < (i:ℝ)*log i/(1247/1000)) (prime_index_lower hl)
      rw [log_div (by positivity) (by norm_num),log_mul h₀.ne' hu₀.ne'] at hl'
      have hgap := log_le_sub_one_of_pos (div_pos hV₀ hu₀)
      rw [log_div hV₀.ne' hu₀.ne'] at hgap
      have hgap' : log V-log (log i) ≤ (V-log i)/log i := by linarith [div_sub_div_same V (log i) (log i),div_self hu₀.ne']
      have hb : (V-log i)/log i ≤ (2/V)*(V-log i) := by
        apply (div_le_iff₀ hu₀).mpr
        have h₁ : 1 ≤ (2/V)*log i := by
          rw [div_mul_eq_mul_div,le_div_iff₀ hV₀]
          change V/2 ≤ _ at hh
          linarith
        nlinarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hiV)]
      simp only [loss,ite_eq_right h]
      dsimp [c]
      linarith
  have hsize : S.card=s := by simp [S,Nat.card_Icc]
  have hsum : (∑ i ∈ S, loss i) ≤ sqrt s*log V := by
    change (∑ i ∈ S, if small i then log V else 0) ≤ _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hLV
    have hsub : S.filter small ⊆ Icc 1 ⌊sqrt (s:ℝ)⌋₊ := by
      intro i hi
      obtain ⟨h,h'⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨(mem_Icc.mp h).1,Nat.le_floor (le_of_lt h')⟩
    have h := card_le_card hsub
    simp only [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact (by exact_mod_cast h : ((S.filter small).card:ℝ) ≤ ⌊sqrt (s:ℝ)⌋₊).trans (Nat.floor_le (sqrt_nonneg _))
  have ha := sum_le_sum hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hsize] at ha
  have hb : (s:ℝ)*(V-1) ≤ ∑ i ∈ S, log (i:ℝ) := sum_log_floor (by omega)
  have hcc := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2/V by positivity)
  change _ ≤ ∑ i ∈ S, log (primeAt i:ℝ)
  change (s:ℝ)*(V+log V-1-c-2/V)-sqrt s*log V ≤ _
  linarith only [ha,hb,hcc,hsum]

theorem prefix_log_bound {s : ℕ} (hs : 100 ≤ s) :
    let V := log (s:ℝ)
    s*(V+log V-(1+log (1247/1000)+2/V+log V/sqrt s)) ≤ prefixLog s := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have he : (s:ℝ)/sqrt s = sqrt s := by
    apply (div_eq_iff (sqrt_pos.mpr hp).ne').mpr
    rw [Real.mul_self_sqrt hp.le]
  have h := lo_sum hs
  dsimp only at h ⊢
  linear_combination h - log (log s)*he

/-- The sum of the first s primes with the explicit linear and constant
errors used by the shortened tail. -/
theorem prefix_weight_bound {s : ℕ} (hs : 100 ≤ s) :
    let V := log (s:ℝ)
    prefixWeight s ≤ 55/100*s^2*(V+log V-115/100)+
      11/10*s*(V+(1/2)*log V)+55001 := by
  let V := log (s:ℝ)
  let S := Icc 1 s
  have hs₀ : 0 ≤ (s:ℝ) := Nat.cast_nonneg _
  have hV : 2 ≤ V := by
    have ha : log 100 = 2*log 10 := by rw [show (100:ℝ)=10^2 by norm_num,log_pow]; norm_num
    have hh := log_le_log (by norm_num : (0:ℝ)<100) (by exact_mod_cast hs : (100:ℝ) ≤ s)
    dsimp [V]
    linarith [log_ten_eq,log_two_gt_d9,log_five_gt_d9]
  have hLV : 65/100 ≤ log V := by linarith [log_le_log (by norm_num : (0:ℝ) < 2) hV,log_two_gt_d9]
  let term (i : ℕ) := 11/10*((i:ℝ)*log i+(i:ℝ)*(log V-65/100))
  have pcount : 99 ≤ Nat.primeCounting 550 := by decide +kernel
  have hp (i : ℕ) (hi : i ∈ S) : (primeAt i:ℝ) ≤ term i + (if i < 100 then (550:ℝ) else 0) := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have hi₀ : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
    by_cases h : i < 100
    · have h₀ : i ≤ Nat.primeCounting ⌊(550:ℝ)⌋₊ := by rw [show ⌊(550:ℝ)⌋₊=550 by norm_num]; omega
      have hh := prime_le_of_count (by norm_num : (0:ℝ) ≤ 550) hl h₀
      have ha : 0 ≤ term i := by
        dsimp [term]
        exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hi₀ (log_nonneg (by exact_mod_cast hl)))
          (mul_nonneg hi₀ (sub_nonneg.mpr hLV)))
      simpa only [ite_eq_left h] using hh.trans (le_add_of_nonneg_left ha)
    · have hbig := prime_index_upper (Nat.le_of_not_gt h)
      have hli : log i ≤ V := log_le_log (by exact_mod_cast hl) (by exact_mod_cast hu)
      have hi_one : 1 < i := by omega
      have hlog : 0 < log i := log_pos (by exact_mod_cast hi_one)
      have hh := log_le_log hlog hli
      simp only [ite_eq_right h,add_zero,term]
      nlinarith only [hbig,mul_le_mul_of_nonneg_left hh hi₀]
  have hextra : (∑ i ∈ S, if i<100 then (550:ℝ) else 0) ≤ 55000 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hsub : S.filter (·<100) ⊆ range 100 := fun _ h => mem_range.mpr (mem_filter.mp h).2
    have h := card_le_card hsub
    rw [card_range] at h
    linarith [show ((S.filter (·<100)).card:ℝ) ≤ 100 by exact_mod_cast h]
  have hsum := sum_le_sum hp
  simp only [sum_add_distrib,term,← mul_sum,← sum_mul] at hsum
  change _ ≤ (55/100:ℝ)*s^2*(V+log V-115/100)+11/10*s*(V+1/2*log V)+55001
  have h₁ : ∑ i ∈ S, (i:ℝ) = (s:ℝ)*((s:ℝ)+1)/2 := sum_id_exact s
  have h₂ : (∑ i ∈ S, (i:ℝ)*log i) ≤ (s:ℝ)^2*V/2-(s:ℝ)^2/4+1/4+s*V := sum_weighted_log (by omega)
  rw [h₁] at hsum
  change (∑ i ∈ S, (primeAt i:ℝ)) ≤ _
  linarith only [hsum,h₂,hextra,hs₀]

end Dobrowolski.PrimeCounting
