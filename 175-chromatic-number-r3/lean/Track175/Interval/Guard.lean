module

public import Track175.Interval.Check
public import Track175.Residual.Slots

@[expose] public section

namespace Track175.Interval.Exact
open Words
set_option maxHeartbeats 800000

theorem read_eq (x i : ℕ) : read x i = digit x i := by
  rw [read,Nat.shiftRight_eq_div_pow,digit,B,pow_mul]

theorem digit_drop (x m i : ℕ) : digit (x >>> (192*m)) i = digit x (m+i) := by
  unfold digit B
  rw [Nat.shiftRight_eq_div_pow,pow_mul,Nat.div_div_eq_div_mul,pow_add]

theorem small_le {y k n i : ℕ} (h : small n k y) (hk : k ≤ 192) (hi : i < n) :
    digit y i ≤ 2^k-1 := by
  have hb : 2^k-1 < B := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    unfold B
    omega
  have he := congrArg (fun z => digit z i) (eq_of_beq h)
  rw [digit_and, digit_unit hi hb] at he
  rw [← he]; exact Nat.and_le_right

theorem unit_slot {i n : ℕ} (hi : i < n) : Slot i (unitWord n) 1 2 := by
  have hd {j : ℕ} (hj : j < n) : digit (unitWord n) j = 1 := by
    simpa using digit_unit hj (show 1 < B from two)
  have he := natural_slot (i := i) (y := unitWord n) (m := 1)
    (fun _ hj => (hd (hj.trans hi)).le)
  simpa [hd hi] using he

def Selected (q i : ℕ) := ∀ a < B, digit (a*q) i = a

theorem high_bits {s a : ℕ} (hs : s = 26 ∨ s = 89) (ha : a < B)
    (h : a &&& (B-2^(s+1)) = 2^184) :
    2^184 ≤ a ∧ a < 2^184+2^(s+1) := by
  have t := congrArg (fun z => z / 2^(s+1)) h
  rw [Nat.and_div_two_pow] at t
  rcases hs with rfl|rfl
  · rw [show (B-2^(26+1))/2^(26+1) = 2^165-1 by decide,
      Nat.and_two_pow_sub_one_of_lt_two_pow (by unfold B at ha; omega)] at t
    omega
  · rw [show (B-2^(89+1))/2^(89+1) = 2^102-1 by decide,
      Nat.and_two_pow_sub_one_of_lt_two_pow (by unfold B at ha; omega)] at t
    omega

theorem guard_sound {i n s q : ℕ} {x v e : ℤ} (hi : i < n) (hs : s = 26 ∨ s = 89)
    (hq : Selected q i) (hx : Slot i x v e) (hw : guard n s q x)
    (he : e ≤ 2^182) (hv : |v| ≤ 2^182) : |v| ≤ 2^s := by
  let a := 2^184+2^s
  let y := ((x + (a:ℤ)*(unitWord n:ℤ)) % (B:ℤ)^n).toNat
  have hy : small n 185 y ∧ y &&& ((B-2^(s+1))*q) = 2^184*q :=
    ⟨(Bool.and_eq_true_iff.mp hw).1,eq_of_beq (Bool.and_eq_true_iff.mp hw).2⟩
  have ht := natural_slot (y := y) (i := i) (m := 2^185-1)
    (fun _ hj => small_le hy.1 (by decide) (hj.trans hi))
  have hcast : (y:ℤ) = (x + (a:ℤ)*(unitWord n:ℤ)) % (B:ℤ)^n :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (pow_pos bpos _).ne')
  rw [hcast] at ht
  have hg := congrArg (fun z => digit z i) hy.2
  rw [digit_and,hq _ (by have := Nat.two_pow_pos (s+1); have := pos; omega),
    hq _ (by decide)] at hg
  have hb := high_bits hs (digit_lt _ _) hg
  have hu : (2:ℕ)^s ≤ 2^89 := by rcases hs with rfl|rfl <;> decide
  have h := hx.add ((unit_slot hi).mul a)
  have hv' := abs_le.mp hv
  rw [mul_one,abs_of_nonneg (Nat.cast_nonneg a)] at h
  rw [pow_succ 2 s] at hb
  have hq' := h.unique (Slot.modulo hi ht) (by unfold B a; omega)
    (by rw [abs_lt]; unfold B a; omega)
  rw [abs_le]
  unfold a at hq'
  rcases hs with rfl|rfl <;> omega

end Track175.Interval.Exact
