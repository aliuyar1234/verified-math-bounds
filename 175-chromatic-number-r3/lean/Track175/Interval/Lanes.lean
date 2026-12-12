module

public import Track175.Interval.Guard

@[expose] public section

namespace Track175.Interval.Exact
open Words
set_option maxHeartbeats 600000

theorem repeated (d n : ℕ) (hd : 0 < d) :
    (B^d-1)*stripesOf d n + 1 = B^(d*n) := by
  have hp := Nat.one_lt_pow hd.ne' (show 1 < B from two)
  have he : B^d-1+1 = B^d := by omega
  induction n with
  | zero => simp [stripesOf]
  | succ n ih =>
    have h : B^(d*(n+1)) = (B^d-1)*(1+B^d*stripesOf d n)+1 := by
      rw [Nat.mul_succ,pow_add, ← ih]
      nlinarith
    rw [show stripesOf d (n+1) = 1+B^d*stripesOf d n from
      Nat.div_eq_of_eq_mul_right (by omega) (by rw [h, Nat.add_sub_cancel]), h]

theorem repeated_succ (d n : ℕ) (hd : 0 < d) :
    stripesOf d (n+1) = 1 + B^d*stripesOf d n := by
  have hp := Nat.one_lt_pow hd.ne' (show 1 < B from two)
  have he : B^d-1+1 = B^d := by omega
  apply Nat.div_eq_of_eq_mul_right (by omega)
  rw [Nat.mul_succ,pow_add,← repeated d n hd]
  apply Nat.sub_eq_of_eq_add
  nlinarith

theorem digit_repeat {d j n l x : ℕ} (hj : j < d) (hl : l < n) (hx : x < B^d) :
    digit (x * stripesOf d n) (d*l+j) = digit x j := by
  induction l generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [repeated_succ d n (by omega), mul_add, mul_one, mul_left_comm x,
        mul_zero,zero_add,digit_low hj]
  | succ l ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [repeated_succ d n (by omega), mul_add, mul_one,mul_left_comm x,
        mul_add,mul_one,add_comm (d*l),add_assoc,digit_shift hx,ih (by omega)]

theorem block_lt {a p k d : ℕ} (ha : a < B) (hk : p+k ≤ d) :
    a * block p k < B^d := by
  have ht := Nat.mul_le_mul_right (unitWord k) (show a ≤ B-1 by omega)
  rw [block,mul_left_comm]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right pos hk)
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_left (by have := unit_spec k; omega) (pow_pos pos _)

theorem block_at {a p k j : ℕ} (ha : a < B) (hj : p ≤ j) (hk : j < p+k) :
    digit (a * block p k) j = a := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [block,mul_left_comm,← zero_add (B^p*_),
    digit_shift (pow_pos pos _),digit_unit (by omega) ha]

theorem block_le {a p k : ℕ} (ha : a < B) (j : ℕ) :
    digit (a * block p k) j ≤ a := by
  by_cases hj : j < p
  · rw [block,mul_left_comm,← zero_add (B^p*_),digit_low hj]
    simp [digit]
  by_cases hk : j < p+k
  · exact (block_at ha (by omega) hk).le
  rw [digit,Nat.div_eq_of_lt (block_lt ha (by omega))]
  simp

def band (n p w : ℕ) := block p w * stripesOf m n

theorem band_sel {n l p w j : ℕ} (hl : l < n) (hw : p+w ≤ m)
    (hj : p ≤ j) (hu : j < p+w) : Selected (band n p w) (m*l+j) := by
  intro a ha
  rw [band,← mul_assoc,digit_repeat (hu.trans_le hw) hl (block_lt ha hw),block_at ha hj hu]

theorem band_le {n p w i a : ℕ} (hi : i < m*n) (hw : p+w ≤ m) (ha : a < B) :
    digit (a * band n p w) i ≤ a := by
  have hm : 0 < m := by decide
  have hd := (Nat.div_lt_iff_lt_mul hm).mpr (show i < n*m by rwa [mul_comm])
  conv_lhs => arg 2; rw [← Nat.div_add_mod i m]
  rw [band,← mul_assoc,digit_repeat (Nat.mod_lt i hm) hd (block_lt ha hw)]
  exact block_le ha _

theorem lane_eq (n j : ℕ) : lane n j = band n j 1 := by
  rw [band,block,show unitWord 1 = 1 by decide,mul_one,lane]

theorem inner_sel {l j n : ℕ} (hl : 1 ≤ l) (hu : l+1 < n) (hj : j < m) :
    Selected (unitWord m * block m 1 * stripesOf m (n-2)) (m*l+j) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
  intro a ha
  rw [block,show unitWord 1 = 1 by decide,mul_one,mul_comm (unitWord m),← mul_assoc,
    mul_left_comm a (B^m),mul_add m 1,mul_one,add_assoc m, mul_assoc (B^m),
    ← zero_add (B^m*_),
    digit_shift (pow_pos pos _),digit_repeat hj (show l < n-2 by omega) (by
      have := block_lt (p := 0) (k := m) (d := m) ha (by omega)
      simpa [block] using this), digit_unit hj ha]

theorem last_sel {l n : ℕ} (hl : 1 ≤ l) (hu : l < n) :
    Selected (B^m * lane (n-1) 1) (m*l+1) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
  intro a ha
  rw [mul_left_comm a (B^m),mul_add m 1,mul_one,add_assoc m,
    ← zero_add (B^m*_),digit_shift (pow_pos pos _),lane_eq]
  exact band_sel (by omega : l < n-1) (by decide : 1+1 ≤ m) le_rfl (by decide) a ha

end Track175.Interval.Exact
