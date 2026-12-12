module

public import FEI.Ladder

/-! The logarithmic gap increments of (R10). The central binomial
recurrence controls the entire unbounded part of the gap sum. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Real

theorem cap_antitone : Antitone cap := by
  have hc : Antitone central := by
    apply antitone_nat_of_succ_le
    intro j
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*j+2 by positivity)
    linarith only [central_step j,central_positive j]
  intro d e h
  exact hc (show (d+1)/2 ≤ (e+1)/2 by omega)

theorem gapJump_one : gapJump 1 = log 3 := by
  norm_num [gapJump,qGap_first.1,qGap_first.2.1]

theorem gapJump_two : gapJump 2 = log 2 := by
  norm_num [gapJump,qGap_first.2.1,qGap_first.2.2]

theorem gapJump_three : gapJump 3 = log 4 := by
  have hh := qGap_tail 0
  norm_num [central,Nat.centralBinom_eq_two_mul_choose,Nat.choose] at hh
  norm_num [gapJump,qGap_first.2.2,hh]

private theorem qGap_cap {d : ℕ} (h : 3 ≤ d) :
    qGap d = cap d / (6*((((d+1)/2 : ℕ) : ℝ)+1)) := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k + 3 := ⟨d-3,by omega⟩
  rw [cap,qGap_tail,show (k+3+1)/2 = k/2+2 by omega]

theorem gapJump_even {d : ℕ} (hd : 4 ≤ d) (he : d%2 = 0) : gapJump d = 0 := by
  have hh : qGap (d-1) = qGap d := by
    rw [qGap_cap (by omega : 3 ≤ d-1),qGap_cap (by omega : 3 ≤ d),
      cap,cap,show (d-1+1)/2 = (d+1)/2 by omega]
  rw [gapJump,hh,div_self (qGap_pos d).ne',log_one]

theorem gapJump_odd {d : ℕ} (hd : 5 ≤ d) (ho : d%2 = 1) :
    gapJump d = log (1+3/(d:ℝ)) := by
  unfold gapJump
  congr 1
  rw [div_eq_iff (qGap_pos d).ne',qGap_cap (by omega : 3 ≤ d-1),
    qGap_cap (by omega : 3 ≤ d),cap,cap]
  obtain ⟨j,rfl⟩ : ∃ j, d = 2*j+1 := ⟨d/2, by omega⟩
  rw [show (2*j+1-1+1)/2 = j by omega, show (2*j+1+1)/2 = j+1 by omega]
  push_cast
  field_simp
  linarith only [congrArg (fun z : ℝ => z*((j:ℝ)+2)) (central_step j)]

theorem gapJump_nn (d : ℕ) : 0 ≤ gapJump d := by
  match d with
  | 0 => simp [gapJump,div_self (qGap_pos 0).ne']
  | 1 => rw [gapJump_one]; exact log_nonneg (by norm_num)
  | 2 => rw [gapJump_two]; exact log_nonneg (by norm_num)
  | 3 => rw [gapJump_three]; exact log_nonneg (by norm_num)
  | j+4 =>
    by_cases h : (j+4)%2 = 0
    · exact (gapJump_even (by omega) h).ge
    rw [gapJump_odd (by omega) (by omega)]
    exact log_nonneg (le_add_of_nonneg_right (by positivity))

theorem gapJump_cap {d : ℕ} (hd : 5 ≤ d) :
    gapJump d * cap d ≤ 3 * (cap (d-1) - cap d) := by
  by_cases he : d%2 = 0
  · rw [gapJump_even (by omega) he,zero_mul]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (cap_antitone (Nat.sub_le _ _)))
  rw [gapJump_odd hd (by omega)]
  have h : log (1+3/(d:ℝ)) ≤ 3/(d:ℝ) := by
    simpa using log_le_sub_one_of_pos (show (0:ℝ) < 1+3/(d:ℝ) by positivity)
  apply (mul_le_mul_of_nonneg_right h (central_positive ((d+1)/2)).le).trans
  unfold cap
  obtain ⟨j,rfl⟩ : ∃ j, d = 2*j+1 := ⟨d/2, by omega⟩
  rw [show (2*j+1-1+1)/2 = j by omega, show (2*j+1+1)/2 = j+1 by omega]
  push_cast
  field_simp
  linarith only [central_step j]

theorem gapJump_tail {n m : ℕ} (hn : 4 ≤ n) (hm : n ≤ m) (u : ℕ → ℝ)
    (hu : ∀ d ≤ m, 0 ≤ u d ∧ u d ≤ cap d) :
    log 3*u m + (∑ j ∈ range m, gapJump (j+1)*u (j+1)) ≤
      3*cap n + (∑ j ∈ range n, gapJump (j+1)*u (j+1)) := by
  have hend : log 3*u m ≤ 3*cap m := by
    have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    exact mul_le_mul (by linarith) (hu _ le_rfl).2 (hu _ le_rfl).1 (by norm_num)
  apply (add_le_add hend le_rfl).trans
  clear hend
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have h := (mul_le_mul_of_nonneg_left (hu (k+1) le_rfl).2 (gapJump_nn _)).trans
      (gapJump_cap (by omega))
    rw [Nat.add_sub_cancel] at h
    rw [sum_range_succ]
    linarith only [h,ih (fun d hd => hu d (by omega))]

end FEI
