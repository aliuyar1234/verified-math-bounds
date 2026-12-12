module

public import Track175.Residual.Slots

@[expose] public section

namespace Track175.Words

def weight (y : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => weight y k + 2^k * ((y &&& mask k : ℕ) : ℤ)

theorem weighted {y m i : ℕ} (hm : ∀ j < N, digit y j ≤ m) (hi : i < N)
    (k : ℕ) (hk : k ≤ 15) :
    Slot i (weight y k) (↑(i%2^k) * (digit y i:ℤ)) (2^k * (2*(m:ℤ))) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.mod_one, Nat.cast_zero, zero_mul, one_mul, weight]
    exact (Slot.zero _).weaken (by positivity)
  | succ k ih =>
    have h : Slot i (↑(y &&& mask k)) (digit (y &&& mask k) i) (2*(m:ℤ)) := by
      apply natural_slot
      intro j hj
      rw [digit_and]
      exact Nat.and_le_left.trans (hm _ (hj.trans hi))
    rw [digit_mask k hk hi] at h
    have hu := (ih (by omega)).add (h.mul (2^k))
    rw [weight, Nat.mod_pow_succ]
    push_cast
    rw [abs_of_nonneg (by positivity : 0 ≤ (2:ℤ)^k)] at hu
    push_cast at hu
    convert hu using 1 <;> ring

theorem weight_slot {y m i : ℕ} (hm : ∀ j < N, digit y j ≤ m) (hi : i < N) :
    Slot i (weight y 15) ((i:ℤ) * digit y i) (2^15 * (2*(m:ℤ))) := by
  simpa only [Nat.mod_eq_of_lt (show i < 2^15 from hi.trans (by decide : N < 2^15))] using
    weighted hm hi 15 le_rfl

theorem ones_slot {i : ℕ} (hi : i < N) : Slot i (unitWord N) 1 2 := by
  have hd {j : ℕ} (hj : j < N) : digit (unitWord N) j = 1 := by
    simpa using digit_unit hj (show 1 < B from two)
  have he := natural_slot (i := i) (y := unitWord N) (m := 1)
    (fun _ hj => (hd (hj.trans hi)).le)
  simpa [hd hi] using he

def signed (y : ℕ) (s : ℤ) := (y:ℤ) - s*unitWord N

def indexed (y : ℕ) (s : ℤ) := weight y 15 - s*weight (unitWord N) 15

def within (x : ℤ) (s : ℕ) :=
  fits (((x + s*(unitWord N:ℤ)) % (B:ℤ)^N).toNat) (2*s-1)

theorem within_sound {x v e : ℤ} {s i : ℕ} (hi : i < N) (hs : 2*s < B)
    (hx : Slot i x v e) (hw : within x s) (he : e + 6*s < B) (hv : |v| + s < B) :
    |v| ≤ s := by
  let y := ((x + s*(unitWord N:ℤ)) % (B:ℤ)^N).toNat
  have hy : fits y (2*s-1) := hw
  have ht := fits_slot hy (by omega) hi
  have hq := fits_bound hy (by omega) hi
  have hcast : (y:ℤ) = (x + s*(unitWord N:ℤ)) % (B:ℤ)^N :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (pow_pos bpos _).ne')
  rw [hcast] at ht
  have h := hx.add ((ones_slot hi).mul s)
  have hu := h.unique (Slot.modulo hi ht) (by rw [abs_of_nonneg (by positivity)]; omega)
    (by rw [abs_lt]; rw [abs_eq_max_neg] at hv; omega)
  rw [abs_le]
  omega

end Track175.Words
