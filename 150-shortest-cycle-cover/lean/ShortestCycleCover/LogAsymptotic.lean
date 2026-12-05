import ShortestCycleCover.LogSaving

namespace ShortestCycleCover.LogSaving

/-- An explicit integral version of the asymptotic coefficient. With h equal
    to the integer part of log₂ m, this gives 12g ≥ h+6-log₂(h+1). -/
theorem asymptotic_twelve (m k : Nat) (mpos : 2 ≤ m)
    (bound : 2*m ≤ k*2^(4*k-6)) :
    m.log2+6 ≤ 4*k+(m.log2+1).log2 := by
  have kpos : 2 ≤ k := by
    by_cases small : k<2
    · have h : k=0 ∨ k=1 := by omega
      rcases h with h|h <;> subst k <;> simp at bound <;> omega
    · omega
  have lower := (Nat.log2_eq_iff (show m≠0 by omega)).mp (rfl : m.log2=m.log2)
  have upper := (Nat.log2_eq_iff (show k≠0 by omega)).mp (rfl : k.log2=k.log2)
  have hp := Nat.mul_lt_mul_of_pos_right upper.2 (Nat.two_pow_pos (4*k-6))
  have p : 2^(m.log2+1)<2^((k.log2+1)+(4*k-6)) := by
    rw [Nat.pow_succ,Nat.pow_add]; omega
  have ep : m.log2+1 < k.log2+1+(4*k-6) := by
    by_cases h : k.log2+1+(4*k-6) ≤ m.log2+1
    · have := Nat.pow_le_pow_right (by decide : 0<2) h; omega
    · omega
  by_cases small : k ≤ m.log2+1
  · have mono : k.log2 ≤ (m.log2+1).log2 := (Nat.le_log2 (by omega)).mpr (Nat.le_trans upper.1 small)
    omega
  · omega

end ShortestCycleCover.LogSaving
