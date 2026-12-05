import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.Linarith

namespace Dobrowolski

open Real

private theorem log_factorial_packing {n : ℕ} (hn : 0 < n) :
    log (n.factorial:ℝ) ≤ n*log n-n+1+log n/2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  change log (Stirling.stirlingSeq (k+1)) ≤ log (Stirling.stirlingSeq 1) at h
  rw [Stirling.log_stirlingSeq_formula, Stirling.log_stirlingSeq_formula,
    log_mul (by norm_num) (by positivity), log_div (by positivity) (exp_pos _).ne',
    log_exp] at h
  norm_num [log_div] at h
  push_cast
  linarith

private theorem log_gamma_mid (k : ℕ) :
    log (Gamma ((k:ℝ)+1/2+1)) ≤ log (k.factorial:ℝ) + log ((k:ℝ)+1)/2 := by
  have h := convexOn_log_Gamma.2
    (show (k:ℝ)+1 ∈ Set.Ioi 0 from (by change 0 < (k:ℝ)+1; positivity))
    (show ((k+1:ℕ):ℝ)+1 ∈ Set.Ioi 0 from (by change 0 < ((k+1:ℕ):ℝ)+1; positivity))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)+1/2=1)
  change log (Gamma ((1/2:ℝ)*((k:ℝ)+1)+1/2*((k+1:ℕ)+1:ℝ))) ≤
    1/2*log (Gamma ((k:ℝ)+1))+1/2*log (Gamma (((k+1:ℕ):ℝ)+1)) at h
  rw [Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.cast_mul,
    log_mul (by positivity) (by positivity)] at h
  push_cast at h
  rw [show (1/2:ℝ)*(k+1)+1/2*(k+1+1) = k+1/2+1 by ring] at h
  linarith

/-- Uniform gamma estimate for the volumes in every positive dimension,
including odd trace degrees. -/
theorem log_gamma_half_dimension {m : ℕ} (hm : 0 < m) :
    let t := (m:ℝ)/2
    log (Gamma (t+1)) ≤ t*log t-t+1+log (m+1:ℝ)/2 := by
  dsimp only
  rcases Nat.even_or_odd m with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · have hk : 0 < k := by omega
    push_cast
    rw [show ((k:ℝ)+k)/2=k by ring,Gamma_nat_eq_factorial]
    have hlog := log_le_log (by exact_mod_cast hk : (0:ℝ)<k)
      (by linarith : (k:ℝ) ≤ k+k+1)
    linarith [log_factorial_packing hk]
  · push_cast
    rw [show (2*(k:ℝ)+1)/2=k+1/2 by ring]
    have hmid := log_gamma_mid k
    by_cases hz : k=0
    · subst k
      norm_num [log_div] at hmid ⊢
      linarith
    have hk : 0 < k := Nat.pos_of_ne_zero hz
    have hk' : (0:ℝ)<k := by exact_mod_cast hk
    have ht : 0 < (k:ℝ)+1/2 := by linarith
    have hlow := log_le_sub_one_of_pos (div_pos hk' ht)
    rw [log_div hk'.ne' ht.ne'] at hlow
    have hprod := (le_div_iff₀ ht).mp (by linarith : log k-log ((k:ℝ)+1/2)+1 ≤ k/(k+1/2))
    have hg := log_le_log (by positivity : 0 < (k:ℝ)+1) (by linarith : (k:ℝ)+1 ≤ 2*k+1+1)
    nlinarith only [log_factorial_packing hk,hmid,hprod,hg]

end Dobrowolski
