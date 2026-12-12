module

public import Track175.Residual.Matrix

@[expose] public section

/-! Simultaneous absolute-value bounds. The bit operations propose a
nonnegative vector u. Only u ≥ z, u ≥ -z and the separate debit limits
are used in the proof. -/
namespace Track175.Words
set_option maxHeartbeats 1000000

def trunc (z : ℤ) := (z % (B:ℤ)^N).toNat

def unsigned (z : ℤ) (m : ℕ) := fits (trunc z) m

def magnitude (z : ℤ) : ℕ :=
  let ones := unitWord N
  let signs : ℕ := 2^160*ones
  let lows : ℕ := (2^160-1)*ones
  let d := trunc (z+(signs:ℤ))
  let neg := (signs - (d &&& signs)) >>> 160
  ((d &&& lows) ^^^ (neg*(2^160-1))) + ones

def magPass (z : ℤ) :=
  let u := magnitude z
  fits u (2^161-1) && unsigned (u+z) (2^162-1) && unsigned (u-z) (2^162-1)

theorem read_unsigned {z v e : ℤ} {i m : ℕ} (hi : i < N) (hm : m < B)
    (hz : Slot i z v e) (h : unsigned z m) (he : e + 2*m < B) (hv : |v| + m < B) :
    0 ≤ v ∧ v ≤ m := by
  have ht := fits_slot (y := trunc z) h hm hi
  have hh := fits_bound (y := trunc z) h hm hi
  have heq : (trunc z:ℤ) = z % (B:ℤ)^N :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (pow_pos bpos _).ne')
  rw [heq] at ht
  have hq := hz.unique (Slot.modulo hi ht) he (by
    have := abs_le.mp (le_of_lt (show |v| < (B:ℤ)-m by omega))
    rw [abs_lt]
    have := le_abs_self v
    have := neg_le_abs v
    omega)
  omega

theorem mag_sound {i : ℕ} {z v e : ℤ} (hi : i < N)
    (hz : Slot i z v e) (he : e ≤ 2^158) (hv : |v| ≤ 2^156) (h : magPass z) :
    |v| ≤ (digit (magnitude z) i:ℤ) := by
  simp only [magPass, Bool.and_eq_true] at h
  obtain ⟨⟨hc,ha⟩,hb⟩ := h
  have hd := fits_bound hc (by decide) hi
  have ht := fits_slot hc (by decide) hi
  have hu : (digit (magnitude z) i:ℤ) + v ≥ 0 := (read_unsigned hi (by decide)
    (ht.add hz) ha (by unfold B; omega) (by unfold B; rw [abs_le] at hv; rw [abs_eq_max_neg]; omega)).1
  have hw : (digit (magnitude z) i:ℤ) - v ≥ 0 := (read_unsigned hi (by decide)
    (ht.sub hz) hb (by unfold B; omega) (by unfold B; rw [abs_le] at hv; rw [abs_eq_max_neg]; omega)).1
  rw [abs_le]
  omega

theorem digit_short {i n : ℕ} (h : n ≤ i) : digit (unitWord n) i = 0 := by
  have h1 := Nat.mul_le_mul_right (unitWord n) (show 1 ≤ B-1 by have := two; omega)
  have h2 := unit_spec n
  have h3 := Nat.pow_le_pow_right pos h
  rw [digit, Nat.div_eq_of_lt (by omega : unitWord n < B^i)]
  rfl

theorem short_slot {i n : ℕ} (h : n ≤ i) : Slot i (unitWord n) 0 2 := by
  have hh : ∀ j < i, digit (unitWord n) j ≤ 1 := by
    intro j _
    rcases lt_or_ge j n with hj|hj
    · simpa using (digit_unit hj (show 1 < B from two)).le
    · rw [digit_short hj]; decide
  simpa only [digit_short h, Nat.cast_zero, Nat.cast_one, mul_one] using natural_slot hh

theorem read_prefix {i : ℕ} {z v e : ℤ} (hi : i < 1200)
    (hz : Slot i z v e) (he : e ≤ 2^158) (hv : |v| ≤ 2^156)
    (h : fits (prefixWord z) (2^161-1)) :
    (↑((prefixWord z >>> (192*i)) % B) - 2^160:ℤ) = v := by
  have hn : i < N := hi.trans (by decide : 1200 < N)
  have ht := fits_slot h (by decide) hn
  have hh := fits_bound h (by decide) hn
  have hcast : (prefixWord z:ℤ) = (z+2^160*(unitWord 1200:ℤ)) % (B:ℤ)^1200 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (pow_pos bpos _).ne')
  rw [hcast] at ht
  have h1 : Slot i (unitWord 1200) 1 2 := by
    have hs {j : ℕ} (hj : j < 1200) : digit (unitWord 1200) j = 1 := by
      simpa using digit_unit hj (show 1 < B from two)
    simpa [hs hi] using (natural_slot (y := unitWord 1200) (m := 1) (i := i)
      (fun _ hj => (hs (hj.trans hi)).le))
  have hu := (hz.add (h1.mul (2^160))).unique (Slot.modulo hi ht)
    (by rw [abs_of_pos (by decide : (0:ℤ)<2^160)]; unfold B; omega)
    (by unfold B; rw [abs_le] at hv; rw [abs_lt]; omega)
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  change (digit (prefixWord z) i:ℤ) - 2^160 = v
  omega

/-- An oversized allowance in the first 1200 places makes the simultaneous
comparison independent of those positions. Their matrices use direct tests. -/
def budgetPass (z limit : ℤ) :=
  unsigned (limit * unitWord N + 2^182 * (unitWord 1200:ℤ) - z) (2^184-1)

theorem budget_sound {i : ℕ} {limit z v e : ℤ} (hi : i < N) (hn : 1200 ≤ i)
    (hz : Slot i z v e) (he : e ≤ 2^186) (hv : |v| ≤ 2^185)
    (hl : |limit| ≤ 2^180) (h : budgetPass z limit) : v ≤ limit := by
  have ht := (((ones_slot hi).mul limit).add ((short_slot hn).mul (2^182))).sub hz
  have hu := (read_unsigned hi (by decide : 2^184-1 < B) ht h
    (by rw [abs_of_pos (by decide : (0:ℤ)<2^182)]; unfold B; omega)
    (by unfold B; rw [abs_le] at hv hl; rw [abs_eq_max_neg]; omega)).1
  omega

end Track175.Words
