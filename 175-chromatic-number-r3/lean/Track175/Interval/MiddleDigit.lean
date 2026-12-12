module

public import Track175.Interval.Guard

@[expose] public section

namespace Track175.Interval.Exact
open Words

theorem mid_error {i : ℕ} {x v e : ℤ} (h : Slot i x v e)
    (he : e < B) (hv : |v| ≤ 2^190) : |mid x i - v| ≤ 1 := by
  obtain ⟨k,hk⟩ := h
  have hp := pow_pos bpos i
  have hh : |x - (k*B+v)*(B:ℤ)^i| < (B:ℤ)^i :=
    lt_of_mul_lt_mul_right (hk.trans_lt (by rw [mul_comm e]; gcongr)) bpos.le
  let z := x + (B:ℤ)/2*B^i
  let w := z / (B:ℤ)^i - k*B
  have hlo : (k*B+v+B/2-1:ℤ) ≤ z/(B:ℤ)^i := by
    rw [Int.le_ediv_iff_mul_le hp]
    unfold z
    linarith [(abs_lt.mp hh).1]
  have hhi : z/(B:ℤ)^i < (k*B+v+B/2+1:ℤ) := by
    rw [Int.ediv_lt_iff_lt_mul hp]
    unfold z
    linarith [(abs_lt.mp hh).2]
  have h₁ : v+(B:ℤ)/2-1 ≤ w ∧ w ≤ v+(B:ℤ)/2 := by unfold w; omega
  have h₂ : 0 ≤ w ∧ w < B := by rw [abs_le] at hv; unfold B at *; omega
  have hm : z/(B:ℤ)^i % B = w := by
    rw [show z/(B:ℤ)^i = w+k*B by unfold w; ring,Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt h₂.1 h₂.2]
  change |z/(B:ℤ)^i % B - (B:ℤ)/2 - v| ≤ 1
  rw [hm,abs_le]
  omega

end Track175.Interval.Exact
