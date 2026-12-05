import Dobrowolski.PrimeCountingData

namespace Dobrowolski.PrimeCounting

open Finset Real Chebyshev
open Nat (primesLE mem_primesLE primesLE_card_eq_primeCounting)

private theorem accepted_set (n B : ℕ) (hB : n < B) (hn : n ≤ 100000) :
    (Ico 0 B).filter (fun t => t ≤ n ∧ Certificates.primeTest t = true) = primesLE n := by
  apply Finset.ext
  intro t
  simp only [mem_filter,mem_Ico,zero_le,true_and,mem_primesLE]
  exact ⟨fun h => ⟨h.2.1,(tested (h.2.1.trans hn)).mp h.2.2⟩,
    fun h => ⟨h.1.trans_lt hB,h.1,(tested (h.1.trans hn)).mpr h.2⟩⟩

private def sumPairs (s : Finset ℕ) : ℕ × ℕ := ∑ p ∈ s, (binWeight p,1)

private theorem summed_atoms (s : Finset ℕ) : (∑ t ∈ s, atom t) =
    sumPairs (s.filter (fun t => t ≤ 100000 ∧ Certificates.primeTest t = true)) := by
  simp only [sumPairs,sum_filter,atom,Prod.mk_zero_zero]

private theorem projections {s : Finset ℕ} {a b : ℕ} (h : sumPairs s = (a,b)) :
    (∑ p ∈ s, binWeight p) = a ∧ s.card = b := by
  constructor
  · simpa only [sumPairs,Prod.fst_sum] using congrArg Prod.fst h
  · simpa only [sumPairs,Prod.snd_sum,sum_const,smul_eq_mul,mul_one] using congrArg Prod.snd h

private theorem stats_of_moments {a b : ℕ} (hmom : moments 17 0=(a,b)) :
    (∑ p ∈ primesLE 100000, binWeight p) = a ∧ (primesLE 100000).card = b :=
  projections (((congrArg sumPairs (accepted_set 100000 (0+2^17) (by decide) le_rfl)).symm.trans
    ((summed_atoms _).symm.trans ((moments_sum 17 0).symm.trans hmom))))

theorem primeCounting_at_cutoff : Nat.primeCounting 100000 = 9592 :=
  (Nat.primesLE_card_eq_primeCounting 100000).symm.trans (stats_of_moments checked_moments).2

private theorem log_weight {p : ℕ} (hp : p ∈ primesLE 100000) :
    binWeight p * log 2 ≤ 8*(log 100000-log p) ∧
      8*(log 100000-log p) ≤ (binWeight p+1)*log 2 := by
  have hs := mem_primesLE.mp hp
  have hpos := hs.2.pos
  have hx : 0 < 100000^8/p^8 := Nat.div_pos (Nat.pow_le_pow_left hs.1 _) (by positivity)
  have h1 := Nat.mul_le_of_le_div _ _ _ (Nat.log2_self_le hx.ne')
  have h2 := (Nat.div_lt_iff_lt_mul (by positivity : 0 < p^8)).mp
    (Nat.lt_log2_self (n := 100000^8/p^8))
  change 2^binWeight p*p^8 ≤ 100000^8 at h1
  change 100000^8 < 2^(binWeight p+1)*p^8 at h2
  have h1' : (2:ℝ)^binWeight p*(p:ℝ)^8 ≤ 100000^8 := by exact_mod_cast h1
  have h2' : (100000:ℝ)^8 ≤ 2^(binWeight p+1)*(p:ℝ)^8 := by exact_mod_cast h2.le
  have lo := log_le_log (by positivity) h1'
  have hi := log_le_log (by positivity) h2'
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at lo
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at hi
  push_cast at lo hi
  exact ⟨by linarith,by linarith⟩

/-- The finite initial condition for both Abel-summation barriers. -/
theorem integral_base :
    (918:ℝ)/1000*100000/(log 100000)^2 ≤ ∫ t in (2:ℝ)..100000, theta t/(t*log t^2) ∧
    (∫ t in (2:ℝ)..100000, theta t/(t*log t^2)) ≤ (138:ℝ)/1000*100000/log 100000 := by
  have hlog : log 100000 = 5*log 10 := by
    rw [show (100000:ℝ)=10^5 by norm_num,log_pow]; norm_num
  have hpos : 0 < log 100000 := log_pos (by norm_num)
  have h := primeCounting_eq_theta_div_log_add_integral (x := 100000) (by norm_num)
  have hθ : theta 100000 = ∑ p ∈ primesLE 100000, log (p:ℝ) := theta_eq_sum_primesLE_log 100000
  obtain ⟨hw,hc⟩ := stats_of_moments checked_moments
  have hw' : ∑ p ∈ primesLE 100000, (binWeight p:ℝ) = 119278 := by exact_mod_cast hw
  have h₁ := Finset.sum_le_sum (s := primesLE 100000) fun p hp => (log_weight hp).1
  have h₂ := Finset.sum_le_sum (s := primesLE 100000) fun p hp => (log_weight hp).2
  simp only [← sum_mul,← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    mul_one,hw',hc,← hθ] at h₁ h₂
  rw [show ⌊(100000:ℝ)⌋₊=100000 by norm_num,← primesLE_card_eq_primeCounting,hc] at h
  have hb := Real.log_two_gt_d9
  have hb' := Real.log_two_lt_d9
  have h₃ : (11:ℝ) ≤ log 100000 := by linarith [Real.log_ten_eq,Real.log_two_gt_d9,Real.log_five_gt_d9]
  have hrel := congrArg (fun y : ℝ => y*log 100000) h
  rw [add_mul,div_mul_cancel₀ _ hpos.ne'] at hrel
  constructor
  · rw [div_le_iff₀ (sq_pos_of_pos hpos)]
    have hi : 10000 ≤ (∫ t in (2:ℝ)..100000, theta t/(t*log t^2))*log 100000 := by
      norm_num only [Nat.cast_ofNat] at h₁ hrel
      linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) hpos.le,h₃]
  · rw [le_div_iff₀ hpos]
    norm_num only [Nat.cast_ofNat] at h₂ hrel
    linarith

end Dobrowolski.PrimeCounting
