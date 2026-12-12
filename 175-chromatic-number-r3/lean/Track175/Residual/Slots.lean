module

public import Track175.Residual.Words
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Track175.Words
set_option maxHeartbeats 1000000

/-- At position i, the contribution of lower places, measured in units
of the preceding place, is bounded by e. Higher places are unrestricted. -/
def Slot (i : ℕ) (x v e : ℤ) : Prop :=
  ∃ k : ℤ, |x - (k*B + v)*(B:ℤ)^i| *B ≤ e*(B:ℤ)^i

theorem bpos : (0 : ℤ) < B := by exact_mod_cast pos

variable {i : ℕ} {x y v w e f : ℤ}

theorem Slot.zero (i : ℕ) : Slot i 0 0 0 := ⟨0, by simp⟩

theorem Slot.weaken (h : Slot i x v e) (hf : e ≤ f) : Slot i x v f := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, hk.trans (mul_le_mul_of_nonneg_right hf (pow_nonneg bpos.le _))⟩

theorem Slot.add (hx : Slot i x v e) (hy : Slot i y w f) : Slot i (x+y) (v+w) (e+f) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hy
  refine ⟨k+l, ?_⟩
  rw [show x+y - ((k+l)*B + (v+w))*(B:ℤ)^i =
    (x - (k*B + v)*(B:ℤ)^i) + (y - (l*B + w)*(B:ℤ)^i) by ring]
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) bpos.le).trans (by
    rw [add_mul _ _ (B:ℤ),add_mul e f]; exact add_le_add hk hl)

theorem Slot.sub (hx : Slot i x v e) (hy : Slot i y w f) : Slot i (x-y) (v-w) (e+f) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hy
  refine ⟨k-l, ?_⟩
  rw [show x-y - ((k-l)*B + (v-w))*(B:ℤ)^i =
    (x - (k*B + v)*(B:ℤ)^i) - (y - (l*B + w)*(B:ℤ)^i) by ring]
  exact (mul_le_mul_of_nonneg_right (abs_sub _ _) bpos.le).trans (by
    rw [add_mul _ _ (B:ℤ),add_mul e f]; exact add_le_add hk hl)

theorem Slot.mul (a : ℤ) (hx : Slot i x v e) : Slot i (a*x) (a*v) (|a| *e) := by
  obtain ⟨k,hk⟩ := hx
  refine ⟨a*k, ?_⟩
  rw [show a*x - (a*k*B + a*v)*(B:ℤ)^i = a*(x - (k*B + v)*(B:ℤ)^i) by ring,
    abs_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

theorem Slot.shift (h : Slot i x v e) : Slot (i+1) (B*x) v e := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k, ?_⟩
  rw [pow_succ', show B*x - (k*B + v)*((B:ℤ)*B^i) = B*(x - (k*B + v)*(B:ℤ)^i) by ring,
    abs_mul, abs_of_pos bpos, mul_assoc, mul_left_comm e]
  exact mul_le_mul_of_nonneg_left hk bpos.le

theorem shift_zero (x : ℤ) : Slot 0 (B*x) 0 0 := ⟨x, by simp [mul_comm]⟩

theorem Slot.unique (hx : Slot i x v e) (hy : Slot i x w f)
    (he : e + f < B) (hv : |v-w| < B) : v = w := by
  obtain ⟨k,hk⟩ := hx.sub hy
  have hp := bpos
  rw [sub_self, zero_sub, abs_neg, abs_mul, abs_of_pos (pow_pos hp i),
    mul_right_comm] at hk
  have hl := le_of_mul_le_mul_right hk (pow_pos hp i)
  have heq : k*B+(v-w) = 0 := by
    by_contra hn
    have hu : (1:ℤ) ≤ |k*B+(v-w)| := by have := abs_pos.mpr hn; omega
    linarith [mul_le_mul_of_nonneg_right hu hp.le]
  rcases lt_trichotomy k 0 with ha|ha|ha
  · have := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) hp.le
    rw [abs_lt] at hv; linarith
  · rw [ha] at heq; linarith
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) hp.le
    rw [abs_lt] at hv; linarith

theorem Slot.modulo {n : ℕ} (hi : i < n) (h : Slot i (x % (B:ℤ)^n) v e) :
    Slot i x v e := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hi
  refine ⟨k + (B:ℤ)^m * (x / (B:ℤ)^n), ?_⟩
  have hh : (B:ℤ)^n = B^i * B * B^m := by rw [hm, pow_add, pow_succ]
  rw [show x - ((k + (B:ℤ)^m * (x / (B:ℤ)^n))*B + v)*(B:ℤ)^i =
    x % (B:ℤ)^n - (k*B + v)*(B:ℤ)^i by
      have hh' := Int.emod_add_mul_ediv x ((B:ℤ)^n)
      rw [← sub_eq_of_eq_add hh'.symm]
      
      linear_combination (x / (B:ℤ)^n) * hh]
  exact hk

theorem natural_slot {y m : ℕ} (hs : ∀ j < i, digit y j ≤ m) :
    Slot i y (digit y i) (2*(m:ℤ)) := by
  have h : y % B^i * B ≤ 2*m*B^i := by
    induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      rw [Nat.mod_pow_succ, add_mul, pow_succ]
      change y % B ^ i * B + B ^ i * digit y i * B ≤ _
      have h1 := ih fun j hj => hs j (by omega)
      have h2 := Nat.mul_le_mul_right B (Nat.mul_le_mul_left (B^i) (hs i (by omega)))
      have h3 := Nat.mul_le_mul_left (m*B^i) two
      linarith
  refine ⟨↑(y/B^i/B), ?_⟩
  have he : (y:ℤ) - (↑(y/B^i/B)*(B:ℤ) + digit y i)*(B:ℤ)^i = (y%B^i:ℕ) := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (show y = y%B^i + (y/B^i/B*B + digit y i)*B^i by
      rw [digit, mul_comm (y/B^i/B), Nat.div_add_mod, mul_comm, Nat.mod_add_div])
  rw [he, abs_of_nonneg (by positivity)]
  exact_mod_cast h

def fits (y m : ℕ) : Bool := (y &&& (m * unitWord N)) == y

theorem fits_bound {y m : ℕ} (h : fits y m) (hm : m < B) {i : ℕ} (hi : i < N) :
    digit y i ≤ m := by
  have he := congrArg (fun z => digit z i) (eq_of_beq h)
  rw [digit_and, digit_unit hi hm] at he
  rw [← he]; exact Nat.and_le_right

theorem fits_slot {y m : ℕ} (h : fits y m) (hm : m < B) {i : ℕ} (hi : i < N) :
    Slot i y (digit y i) (2*(m:ℤ)) :=
  natural_slot fun _ hj => fits_bound h hm (hj.trans hi)

end Track175.Words
