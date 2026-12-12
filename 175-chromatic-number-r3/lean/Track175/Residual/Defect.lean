module

public import Track175.Residual.Check

@[expose] public section

namespace Track175.Words
set_option maxHeartbeats 1000000

variable {a b : ℤ} {y i : ℕ}

theorem test_parts (h : test a b y) :
    fits y (2^106-1) ∧ center y 0 = S ∧ within (defect a b y) (2^40) := by
  simpa only [test, Bool.and_eq_true, beq_iff_eq, and_assoc] using h

theorem center_bound (h : test a b y) (hi : i < N) : |center y i| ≤ 2^106 := by
  have hh := fits_bound (test_parts h).1 (by decide) hi
  unfold center S
  rw [abs_le]
  omega

theorem poly_slot (h : test a b y) (hi : i < N) :
    Slot i (poly y) (center y i) (2^108) :=
  ((fits_slot (test_parts h).1 (by decide) hi).sub ((ones_slot hi).mul S)).weaken (by decide)

theorem deriv_slot (h : test a b y) (hi : i < N) :
    Slot i (deriv y) (i * center y i) (2^123) := by
  have ho {j : ℕ} (hj : j < N) : digit (unitWord N) j = 1 := by
    simpa using digit_unit hj (show 1 < B from two)
  have he := (weight_slot (m := 2^106-1) (y := y)
    (fun _ hj => fits_bound (test_parts h).1 (by decide) hj) hi).sub
      ((weight_slot (m := 1) (y := unitWord N) (fun _ hj => (ho hj).le) hi).mul S)
  rw [ho hi, Nat.cast_one, mul_one, mul_comm S (i:ℤ), ← mul_sub] at he
  exact he.weaken (by decide)

def resid (a b : ℤ) (y : ℕ) (n : ℕ) :=
  b * (((n:ℤ)+2) * center y (n+2)) + b * (n * center y n + center y n) -
    a * (2 * (((n:ℤ)+1)*center y (n+1)) + center y (n+1))

theorem defect_slot (h : test a b y) (ha : |a| ≤ b) (hb : b ≤ 4500000)
    (hi : i+2 < N) : Slot (i+2) (defect a b y) (resid a b y i) (2^150) := by
  have hp : |b| = b := abs_of_nonneg ((abs_nonneg _).trans ha)
  have h1 : i+1 < N := by omega
  have h0 : i < N := by omega
  have he := ((deriv_slot h hi).mul b).add
    ((((deriv_slot h h0).add (poly_slot h h0)).mul b).shift.shift)
  have ht := he.sub (((((deriv_slot h h1).mul 2).add (poly_slot h h1)).mul a).shift)
  push_cast at ht
  exact ht.weaken (by rw [hp, abs_of_pos (by decide : (0:ℤ)<2)]; omega)

theorem times_bound {x c : ℤ} (hc : |c| ≤ 4500000) (hx : |x| ≤ 2^123) :
    |c*x| ≤ 2^146 := by
  rw [abs_mul]
  exact (mul_le_mul hc hx (abs_nonneg _) (by decide)).trans (by decide)

theorem idx_bound (h : test a b y) (hi : i < N) :
    |(i:ℤ)*center y i| ≤ 2^121 := by
  have ht : |(i:ℤ)| ≤ 2^15 := by rw [abs_of_nonneg (by positivity)]; unfold N at hi; omega
  rw [abs_mul]
  exact (mul_le_mul ht (center_bound h hi) (abs_nonneg _) (by decide)).trans (by decide)

theorem resid_bound (h : test a b y) (ha : |a| ≤ b) (hb : b ≤ 4500000)
    (hi : i+2 < N) : |resid a b y i| ≤ 2^149 := by
  have h1 : i+1 < N := by omega
  have h0 : i < N := by omega
  have hp : |b| ≤ 4500000 := (abs_of_nonneg ((abs_nonneg _).trans ha)).le.trans hb
  have ht := idx_bound h hi
  have hu := idx_bound h h1
  push_cast at ht hu
  have hx := times_bound hp (ht.trans (by decide : (2:ℤ)^121 ≤ 2^123))
  have hy := times_bound hp ((abs_add_le _ _).trans ((add_le_add (idx_bound h h0)
    (center_bound h h0)).trans (by decide : (2:ℤ)^121+2^106 ≤ 2^123)))
  have hz := times_bound (ha.trans hb) (x := 2 * (((i:ℤ)+1)*center y (i+1)) + center y (i+1))
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by decide : (0:ℤ)<2)]
      have := center_bound h h1
      omega)
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hz).trans
    (by decide))

theorem residual_small (h : test a b y) (ha : |a| ≤ b) (hb : b ≤ 4500000)
    (hi : i+2 < N) : |resid a b y i| ≤ 2^40 :=
  within_sound hi (by decide) (defect_slot h ha hb hi) (test_parts h).2.2
    (by decide) ((add_le_add_left (resid_bound h ha hb hi) _).trans_lt (by decide))

theorem initial_small (h : test a b y) (ha : |a| ≤ b) (hb : b ≤ 4500000) :
    |b * center y 1 - a * S| ≤ 2^40 := by
  have hp : |b| ≤ 4500000 := (abs_of_nonneg ((abs_nonneg _).trans ha)).le.trans hb
  have h1 : 1 < N := by decide
  have h0 : 0 < N := by decide
  have he := ((deriv_slot h h1).mul b).add
    ((shift_zero (b * (deriv y + poly y))).shift)
  have ht := he.sub (((((deriv_slot h h0).mul 2).add (poly_slot h h0)).mul a).shift)
  simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero, mul_zero, zero_add,
    (test_parts h).2.1] at ht
  have hh : Slot 1 (defect a b y) (b * center y 1 - a * S) (2^150) :=
    ht.weaken (by rw [abs_of_pos (by decide : (0:ℤ)<2)]; omega)
  apply within_sound h1 (by decide) hh (test_parts h).2.2 (by decide)
  have hx := times_bound hp ((center_bound h h1).trans (by decide : (2:ℤ)^106 ≤ 2^123))
  have hy := times_bound (ha.trans hb) (show |S| ≤ 2^123 by decide)
  have := (abs_sub _ _).trans (add_le_add hx hy)
  unfold B; omega

end Track175.Words
