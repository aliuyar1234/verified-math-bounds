module

public import Track175.Interval.Weights

@[expose] public section

namespace Track175.Interval.Exact
open Words
set_option maxHeartbeats 600000

def entry (y l j : ℕ) := get y (m*l+j) O

theorem packed {n y : ℕ} (h : small (m*n) 65 y) : Packed n y :=
  fun _ hi => (small_le h (by decide) hi).trans (Nat.sub_le _ _)

theorem entry_bound {n y l j : ℕ} (h : Packed n y) (hl : l < n) (hj : j < m) :
    |entry y l j| ≤ 2^64 := by
  have := h (m*l+j) (by unfold m at *; omega)
  rw [entry,get,read_eq,O,abs_le]
  omega

theorem col_read {q i : ℕ} (h : Selected q i) (y : ℕ) :
    digit (y &&& fieldMask q) i = digit y i := by
  rw [digit_and,fieldMask,h _ (by have := pos; omega)]
  exact (Nat.and_two_pow_sub_one_eq_mod (digit y i) 192).trans (Nat.mod_eq_of_lt (digit_lt _ _))

theorem offset_slots {l j n p w y : ℕ} (hy : Packed n y) (hl : l < n)
    (hw : p+w ≤ m) (hj : p ≤ j) (hu : j < p+w) :
    let i := m*l+j
    let q := band n p w
    Tight i (y &&& fieldMask q) ∧ Tight i (O*q) ∧
    digit (y &&& fieldMask q) i = digit y i ∧ digit (O*q) i = O := by
  have hh := band_sel hl hw hj hu
  refine ⟨?_,?_,col_read hh y,hh O (by decide)⟩
  · intro i hi
    rw [digit_and]
    exact Nat.and_le_left.trans (tight_of_packed hy hl (hu.trans_le hw) i hi)
  · intro i hi
    exact (band_le (by unfold m at *; omega : i < m*n) hw (by decide : O < B)).trans (by decide)

theorem radius_slot {l j y n : ℕ} (hy : Packed n y) (hl : l < n)
    (hj : 2 ≤ j) (hu : j < m) :
    Slot (m*l+j) (sumR n y) ((radius j:ℤ)*entry y l j) (2^78) := by
  have ho : Packed n (O*unitWord (m*n)) := by
    intro i hi
    rw [digit_unit hi (by decide)]
    decide
  have ht := (weightedR hl hj hu hy).sub (weightedR hl hj hu ho)
  rw [digit_unit (by unfold m at *; omega) (by decide),← mul_sub] at ht
  rw [entry,get,read_eq]
  exact ht.weaken (by norm_num)

theorem degree_slot {l j y n p w : ℕ} (hy : Packed n y) (hl : l < n) (hn : n ≤ 256)
    (hw : p+w ≤ m) (hj : p ≤ j) (hu : j < p+w) :
    Slot (m*l+j) (sumL y (band n p w)) ((l:ℤ)*entry y l j) (2^75) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := offset_slots hy hl hw hj hu
  have ht := (weightedL (hl.trans_le hn) (hu.trans_le hw) h₁).sub
    (weightedL (hl.trans_le hn) (hu.trans_le hw) h₂)
  rw [h₃,h₄,← mul_sub] at ht
  rw [entry,get,read_eq]
  exact ht.weaken (by norm_num)

theorem field_slot {l j y n p w : ℕ} (hy : Packed n y) (hl : l < n)
    (hw : p+w ≤ m) (hj : p ≤ j) (hu : j < p+w) :
    Slot (m*l+j) ((y &&& fieldMask (band n p w) : ℕ) - (O:ℤ)*band n p w)
      (entry y l j) (2^67) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := offset_slots hy hl hw hj hu
  have ht := (natural_slot h₁).sub (natural_slot h₂)
  rw [h₃,h₄,Nat.cast_mul] at ht
  rw [entry,get,read_eq]
  exact ht.weaken (by norm_num)

theorem column_slot {l j y n : ℕ} (hy : Packed n y) (hl : l < n) (hj : j < m) :
    Slot (m*l+j) (column n y j) (entry y l j) (2^67) := by
  rw [column,lane_eq]
  exact field_slot hy hl hj le_rfl (by omega)

theorem shift_slots {i : ℕ} {x v e : ℤ} (h : Slot i x v e) (j : ℕ) :
    Slot (j+i) ((B:ℤ)^j*x) v e := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ',mul_assoc,show j+1+i = j+i+1 by omega]
    exact ih.shift

theorem drop_slot {i : ℕ} {x v e : ℤ} (h : Slot (i+1) x v e) (hi : 1 ≤ i) :
    Slot i (x/B) v (e+1) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  rw [pow_succ,← mul_assoc,← mul_assoc e] at hk
  have he := le_of_mul_le_mul_right hk bpos
  have hh : (x/B-(k*B+v)*(B:ℤ)^i)*B =
      x-(k*B+v)*(B:ℤ)^i*B - x%B := by
    linarith [Int.emod_add_mul_ediv x (B:ℤ)]
  have hb : (B:ℤ) ≤ (B:ℤ)^i := by
    simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ B by decide) hi
  conv_lhs => rhs; rw [← abs_of_pos bpos]
  rw [← abs_mul,hh,add_mul e 1,one_mul]
  exact (abs_sub _ _).trans (add_le_add he
    (by rw [abs_of_nonneg (Int.emod_nonneg _ bpos.ne')]; exact (Int.emod_lt_of_pos _ bpos).le.trans hb))

end Track175.Interval.Exact
