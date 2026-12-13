module

public import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The modified five-coordinate counts in Section 37

The coordinates of a smooth integer with exponents i,j,k,l,m are
(i+k,j,k,l,m). The inverse bases are 1/2, 1/3, 2/5, 1/7, 1/p.
The two relevant tests only see the first 3,2,1,2,1 levels.
-/

@[expose] public section
namespace HerzogSchonheim.Theta

def event (p a b c d e : ℕ) : Prop :=
  ∃ i j k l m : ℕ, i + k ≤ a ∧ j ≤ b ∧ k ≤ c ∧ l ≤ d ∧ m ≤ e ∧
    8 ≤ 2 ^ i * 3 ^ j * 5 ^ k * 7 ^ l * p ^ m

def high (a b c d e : ℕ) : Bool := decide (
  3 ≤ a ∨ 2 ≤ b ∨ 2 ≤ d ∨ 1 ≤ e ∨
  (1 ≤ d ∧ 1 ≤ a) ∨ (1 ≤ d ∧ 1 ≤ b) ∨
  (2 ≤ a ∧ 1 ≤ b) ∨ (2 ≤ a ∧ 1 ≤ c) ∨ (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c))

/-- The nine generators suffice for every exponent vector, without a
cutoff on the order of the finite group. -/
theorem event_iff {p : ℕ} (hp : 8 ≤ p) (a b c d e : ℕ) :
    event p a b c d e ↔ high a b c d e = true := by
  simp only [high, decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,k,l,m,ha,hb,hc,hd,he,h⟩
    by_contra ht
    have hm : m = 0 := by omega
    subst m
    by_cases hl : l = 0
    · subst l
      by_cases hk : k = 0
      · subst k
        by_cases hj : j = 0
        · subst j
          have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases hi with rfl | rfl | rfl <;> norm_num at h
        · have hj' : j = 1 := by omega
          have hi : i = 0 ∨ i = 1 := by omega
          rcases hi with rfl | rfl <;> norm_num [hj'] at h
      · have hk' : k = 1 := by omega
        have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        norm_num [hi, hj, hk'] at h
    · have hl' : l = 1 := by omega
      have hi : i = 0 := by omega
      have hk : k = 0 := by omega
      have hj : j = 0 := by omega
      norm_num [hi, hj, hk, hl'] at h
  · intro h
    rcases h with ha | hb | hd | he | ⟨hd,ha⟩ | ⟨hd,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨ha,hb,hc⟩
    · exact ⟨3,0,0,0,0,ha,by norm_num⟩
    · exact ⟨0,2,0,0,0,by norm_num [hb]⟩
    · exact ⟨0,0,0,2,0,by norm_num [hd]⟩
    · exact ⟨0,0,0,0,1,by simp [he, hp]⟩
    · exact ⟨1,0,0,1,0,by norm_num [hd, ha]⟩
    · exact ⟨0,1,0,1,0,by norm_num [hd, hb]⟩
    · exact ⟨2,1,0,0,0,by norm_num [ha, hb]⟩
    · exact ⟨1,0,1,0,0,by norm_num [ha, hc]⟩
    · exact ⟨0,1,1,0,0,by norm_num [ha, hb, hc]⟩

def affine (a _b _c d _e : ℕ) : Bool := decide (3 ≤ a ∨ (1 ≤ a ∧ 1 ≤ d))

theorem capped (a b c d e : ℕ) :
    high (min a 3) (min b 2) (min c 1) (min d 2) (min e 1) = high a b c d e ∧
    affine (min a 3) (min b 2) (min c 1) (min d 2) (min e 1) = affine a b c d e := by
  simp only [high, affine, le_min_iff]
  simp

/-- Expectation at the first k levels of a geometric variable with tail r^j.
The final branch retains the entire tail. -/
def geometric (r : ℚ) : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | k + 1, f => (1 - r) * f 0 + r * geometric r k (fun j => f (j + 1))

theorem geometric_tail (r : ℚ) (k j : ℕ) (hj : j ≤ k) :
    geometric r k (fun i => if j ≤ i then 1 else 0) = r ^ j := by
  induction k generalizing j with
  | zero => simp [geometric, show j = 0 by omega]
  | succ k ih =>
    cases j with
    | zero =>
      have hh := ih 0 (Nat.zero_le k)
      simp only [Nat.zero_le, ite_true, pow_zero] at hh
      simp only [geometric, Nat.zero_le, ite_true, pow_zero, hh]
      ring
    | succ j =>
      simp only [geometric, ite_eq_right (by omega : ¬ j + 1 ≤ 0), Nat.succ_le_succ_iff,
        mul_zero, zero_add, ih j (by omega), pow_succ']

def prob (p : ℕ) (test : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : ℚ :=
  geometric (1/2) 3 fun a => geometric (1/3) 2 fun b =>
    geometric (2/5) 1 fun c => geometric (1/7) 2 fun d =>
      geometric (1/p) 1 fun e => if test a b c d e then 1 else 0

def cost (p : ℕ) : ℚ :=
  (2 / 1) * (3 / 2) * (5 / 4) * (7 / 6) * (p / ((p : ℚ) - 1)) * prob p high

set_option maxHeartbeats 800000 in
theorem counts : cost 11 = 341 / 168 ∧ cost 13 = 1315 / 672 ∧
    prob 11 affine = 5 / 28 ∧ prob 13 affine = 5 / 28 := by
  decide +kernel

theorem final_bounds {p : ℕ} (hp : p = 11 ∨ p = 13) :
    cost p < 21 / 10 ∧ prob p affine = 5 / 28 := by
  obtain ⟨ha, hb, hc, hd⟩ := counts
  rcases hp with rfl | rfl
  · exact ⟨ha.trans_lt (by norm_num), hc⟩
  · exact ⟨hb.trans_lt (by norm_num), hd⟩

end HerzogSchonheim.Theta
