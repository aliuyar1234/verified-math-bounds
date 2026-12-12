module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Parallel integer arithmetic for the angular certificates. Each block of
192 bits represents one degree. The masks select whole blocks by the binary
digits of the degree. -/
namespace Track175.Words
set_option maxHeartbeats 1000000

def B : ℕ := 2^192
def N : ℕ := 16385

theorem two : 2 ≤ B := by decide
theorem pos : 0 < B := by decide

def digit (y i : ℕ) := y / B^i % B

theorem digit_lt (y i : ℕ) : digit y i < B := Nat.mod_lt _ pos

theorem digit_and (x y i : ℕ) :
    digit (x &&& y) i = digit x i &&& digit y i := by
  unfold digit B
  rw [← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem digit_shift {a m : ℕ} (h : a < B^m) (y i : ℕ) :
    digit (a + B^m*y) (m+i) = digit y i := by
  unfold digit
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by have := pos; positivity),
    Nat.div_eq_of_lt h, zero_add]

theorem digit_low {m i : ℕ} (h : i < m) (a y : ℕ) :
    digit (a + B^m*y) i = digit a i := by
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self a, ← pow_succ]
  obtain ⟨k,hk⟩ := pow_dvd_pow B h
  rw [hk, mul_assoc, Nat.add_mul_mod_self_left]

def unitWord (n : ℕ) := (B^n-1)/(B-1)

theorem unit_spec (n : ℕ) : (B-1)*unitWord n + 1 = B^n := by
  induction n with
  | zero => simp [unitWord]
  | succ n ih =>
    have h : B^(n+1) = (B-1)*(1+B*unitWord n)+1 := by
      rw [pow_succ, ← ih]
      have hB : B-1+1 = B := by have := pos; omega
      nlinarith
    rw [show unitWord (n+1) = 1+B*unitWord n from
      Nat.div_eq_of_eq_mul_right (by have := two; omega) (by rw [h, Nat.add_sub_cancel]), h]

theorem unit_succ (n : ℕ) : unitWord (n+1) = 1+B*unitWord n := by
  apply Nat.div_eq_of_eq_mul_right (by have := two; omega)
  rw [pow_succ, ← unit_spec]
  have hB : B-1+1 = B := by have := pos; omega
  apply Nat.sub_eq_of_eq_add
  nlinarith

theorem digit_unit {i n : ℕ} (hi : i < n) {a : ℕ} (ha : a < B) :
    digit (a * unitWord n) i = a := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [unit_succ, mul_add, mul_one, mul_left_comm a B]
    cases i with
    | zero => simp [digit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    | succ i =>
      rw [show i+1 = 1+i by omega, ← pow_one B, digit_shift (by simpa using ha)]
      exact ih (by omega)

def stripes (m n : ℕ) := ((B^m)^(2*n)-1)/(B^m+1)*B^m

theorem geom (x : ℕ) (hx : 0 < x) (n : ℕ) :
    (x+1)*((x^(2*n)-1)/(x+1)) + 1 = x^(2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let q := (x^(2*n)-1)/(x+1)
    have h : x^(2*(n+1)) = (x+1)*(x-1+x^2*q)+1 := by
      rw [mul_add, mul_one, pow_add, ← ih]
      change ((x+1)*q+1)*x^2 = _
      have ht : (x+1)*(x-1)+1=x^2 := by
        have hu : x-1+1=x := by omega
        nlinarith
      rw [mul_add (x+1) (x-1), add_right_comm _ _ 1, ht]
      ring
    rw [h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega : 0 < x+1)]

theorem stripes_succ (m n : ℕ) :
    stripes m (n+1) = (B^m-1)*B^m + B^(m+m)*stripes m n := by
  let x := B^m
  have hx : 0 < x := pow_pos pos _
  let q := (x^(2*n)-1)/(x+1)
  have he : (x+1)*q + 1 = x^(2*n) := geom x hx n
  have ht : (x+1)*(x-1)+1=x^2 := by
    have hu : x-1+1=x := by omega
    nlinarith
  have h : x^(2*(n+1)) = (x+1)*(x-1+x^2*q)+1 := by
    rw [mul_add, mul_one, pow_add, ← he, mul_add (x+1) (x-1), add_right_comm _ _ 1, ht]
    ring
  rw [pow_add]
  change ((x^(2*(n+1))-1)/(x+1))*x = (x-1)*x + x*x*(q*x)
  rw [h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega : 0 < x+1)]
  ring

theorem digit_ones {i m : ℕ} (hi : i < m) :
    digit (B^m-1) i = B-1 := by
  rw [← unit_spec, Nat.add_sub_cancel, digit_unit hi (by have := pos; omega)]

theorem digit_stripes {i m n : ℕ} (hm : 0 < m) (hi : i < (m+m)*n) :
    digit (stripes m n) i = if i/m%2 = 1 then B-1 else 0 := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [stripes_succ]
    by_cases h : i < m+m
    · rw [digit_low h]
      by_cases h' : i < m
      · rw [Nat.div_eq_of_lt h', mul_comm, ← zero_add (B^m * _), digit_low h']
        simp [digit]
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h')
        have hk : k < m := by omega
        have h1 : (m+k)/m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [mul_comm, ← zero_add (B^m * _), digit_shift (pow_pos pos _), digit_ones hk, h1]
        rfl
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      have hk : k < (m+m)*n := by rw [Nat.mul_succ] at hi; omega
      have hlt : (B^m-1)*B^m < B^(m+m) := by
        rw [pow_add]
        have := pow_pos pos m
        exact Nat.mul_lt_mul_of_pos_right (by omega) this
      rw [digit_shift hlt, ih hk, show m+m+k=k+2*m by omega, Nat.add_mul_div_right _ _ hm,
        Nat.add_mod_right]

def mask (k : ℕ) := stripes (2^k) (2^(14-k))

theorem digit_mask (k : ℕ) (hk : k < 15) {i : ℕ} (hi : i < N) (y : ℕ) :
    digit (y &&& mask k) i = (i/2^k%2)*digit y i := by
  have hl : i < (2^k+2^k)*2^(14-k) := by
    rw [add_mul, ← pow_add, Nat.add_sub_of_le (show k ≤ 14 by omega)]
    unfold N at hi
    omega
  rw [digit_and, mask, digit_stripes (by positivity) hl]
  split
  · rename_i he
    rw [he, one_mul]
    exact (Nat.and_two_pow_sub_one_eq_mod (digit y i) 192).trans (Nat.mod_eq_of_lt (digit_lt _ _))
  · rename_i he
    rw [Nat.and_zero, show i/2^k%2 = 0 by omega, zero_mul]

end Track175.Words
