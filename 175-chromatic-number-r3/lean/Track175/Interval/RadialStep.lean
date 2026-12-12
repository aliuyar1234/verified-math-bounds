module

public import Track175.Interval.RadialSlots

@[expose] public section

namespace Track175.Interval.Exact
open Words
set_option maxHeartbeats 450000

theorem packed_drop {n y : ℕ} (h : Packed n y) : Packed (n-1) (y >>> (192*m)) := by
  intro i hi
  rw [digit_drop]
  apply h
  unfold m at *
  omega

theorem entry_drop (y l j : ℕ) :
    entry (y >>> (192*m)) l j = entry y (l+1) j := by
  simp only [entry,get,read_eq,digit_drop]
  rw [show m*(l+1)+j = m+(m*l+j) by unfold m; omega]

theorem rr_bound {k r l : ℕ} {u v w : ℤ} (hk : k ≤ 27248) (hr : r ≤ 1500) (hl : l < 256)
    (hu : |u| ≤ 2^64) (hv : |v| ≤ 2^64) (hw : |w| ≤ 2^64) :
    |(k:ℤ)*(r*u+r*v)-2000*(2*(l*w)+w)| ≤ 2^182 := by
  have ha : |(r:ℤ)| ≤ 1500 := by simpa using hr
  have hb : |(l:ℤ)| ≤ 256 := by simpa using hl.le
  have hc : |(k:ℤ)| ≤ 27248 := by simpa using hk
  have hh : |(r:ℤ)*u+r*v| ≤ 1500*2^64+1500*2^64 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul ha hu (abs_nonneg _) (by norm_num))
      (mul_le_mul ha hv (abs_nonneg _) (by norm_num))
  have hg : |2*((l:ℤ)*w)+w| ≤ 2*(256*2^64)+2^64 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hb hw (abs_nonneg _) (by norm_num))
      (by norm_num)) hw
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2000)]
  exact (add_le_add (mul_le_mul hc hh (abs_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℤ) ≤ 2000))).trans (by norm_num)

theorem radial_step {k s c y l j : ℕ} (hk : k ≤ 27248) (ht : shellCheck k s c y)
    (hj : 2 ≤ j) (hu : j < m) (hl : l+2 < rows k) :
    |(k:ℤ)*(radius j*entry y l j+radius j*entry y (l+2) j) -
       2000*(2*((↑(l+1:ℕ):ℤ)*entry y (l+1) j)+entry y (l+1) j)| ≤ 2^26 := by
  simp only [shellCheck,Bool.and_eq_true] at ht
  have hy := packed ht.1.1.1.1.1
  have hn : rows k ≤ 256 := by unfold rows; split <;> decide
  have h₁ := shift_slots (radius_slot hy (show l < rows k by omega) hj hu) m
  rw [show m+(m*l+j) = m*(l+1)+j by unfold m; omega] at h₁
  have h₂ := radius_slot (packed_drop hy) (show l+1 < rows k-1 by omega) hj hu
  rw [entry_drop] at h₂
  have h₃ := degree_slot hy (show l+1 < rows k by omega) hn
    (by decide : 2+19 ≤ m) hj hu
  have h₄ := field_slot hy (show l+1 < rows k by omega)
    (by decide : 2+19 ≤ m) hj hu
  have hx := ((h₁.add h₂).mul k).sub (((h₃.mul 2).add h₄).mul 2000)
  apply guard_sound (by unfold m at *; omega : m*(l+1)+j < m*rows k) (Or.inl rfl)
    (inner_sel (by omega) hl hu) hx ht.1.2
  · rw [abs_of_nonneg (Nat.cast_nonneg k)]
    norm_num
    omega
  · exact rr_bound hk (radius_bound hj hu).2 (by omega)
      (entry_bound hy (by omega) hu) (entry_bound hy hl hu) (entry_bound hy (by omega) hu)

theorem slope_step {k s c y l : ℕ} (hk : k ≤ 27248) (ht : shellCheck k s c y)
    (hl : l+1 < rows k) :
    |2000*(entry y (l+1) 1 + (↑(l+1:ℕ):ℤ)*entry y (l+1) 2 + entry y (l+1) 2) -
      (k:ℤ)*1000*entry y l 2| ≤ 2^26 := by
  simp only [shellCheck,Bool.and_eq_true] at ht
  have hy := packed ht.1.1.1.1.1
  have hn : rows k ≤ 256 := by unfold rows; split <;> decide
  have hd' := degree_slot (p := 2) (w := 1) (j := 2) hy hl hn
    (by decide) (by decide) (by decide)
  rw [← lane_eq] at hd'
  have hd := drop_slot (i := m*(l+1)+1) hd' (by omega)
  have hv (a : ℕ) (ha : a < rows k) :
      Slot (m*a+1) (column (rows k) y 2 / B) (entry y a 2) (2^67+1) := by
    exact drop_slot (i := m*a+1) (column_slot hy ha (by decide : 2 < m)) (by omega)
  have h₁ := shift_slots (hv l (by omega)) m
  rw [show m+(m*l+1) = m*(l+1)+1 by unfold m; omega] at h₁
  have h₂ := ((column_slot hy hl (by decide : 1 < m)).add hd).add (hv _ hl)
  have hx := (h₂.mul 2000).sub (h₁.mul (k*1000))
  rw [← mul_assoc ((k:ℤ)*1000)] at hx
  apply guard_sound (by unfold m at *; omega : m*(l+1)+1 < m*rows k) (Or.inl rfl)
    (last_sel (by omega) hl) hx ht.2
  · rw [abs_of_nonneg (by positivity : 0 ≤ (k:ℤ)*1000)]
    norm_num
    omega
  · have hh := abs_le.mp (entry_bound hy hl (by decide : 1 < m))
    have hg := abs_le.mp (entry_bound hy hl (by decide : 2 < m))
    have hf := abs_le.mp (entry_bound hy (show l < rows k by omega) (by decide : 2 < m))
    have hc : (↑(l+1:ℕ):ℤ) ≤ 256 := by omega
    have hb : (k:ℤ) ≤ 27248 := by omega
    have h₃ := mul_le_mul_of_nonneg_left hg.2 (Int.natCast_nonneg (l+1))
    have h₄ := mul_le_mul_of_nonneg_left hg.1 (Int.natCast_nonneg (l+1))
    have h₅ := mul_le_mul_of_nonneg_left hf.2 (Int.natCast_nonneg k)
    have h₆ := mul_le_mul_of_nonneg_left hf.1 (Int.natCast_nonneg k)
    rw [abs_le]
    constructor <;> linarith only [h₃,h₄,h₅,h₆,hc,hb,hh,hg]

end Track175.Interval.Exact
