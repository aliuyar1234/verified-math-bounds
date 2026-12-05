import MinimumOverlap.Dual

namespace MinimumOverlap.Certificate.Dual
namespace Coeffs

def Full : Nat → Coeffs → Prop
  | 0, .leaf _ => True
  | n+1, .split e o => Full n e ∧ Full n o
  | _, _ => False

def value : Coeffs → (Nat → ℝ) → ℝ
  | .leaf w, x => w*x 0
  | .split e o, x => e.value (fun j => x (2*j)) + o.value (fun j => x (2*j+1))

theorem fromArray_full (a : Array Int) (d s h : Nat) : (fromArray a d s h).Full d := by
  induction d generalizing s h with
  | zero => trivial
  | succ d ih => exact ⟨ih .., ih ..⟩

theorem bump_full {v : Coeffs} {d : Nat} (h : v.Full d) (i : Nat) (w : Int) :
    (v.bump i w).Full d := by
  induction d generalizing v i with
  | zero => cases v <;> trivial
  | succ d ih =>
    cases v with
    | leaf => contradiction
    | split e o =>
      change e.Full d ∧ o.Full d at h
      simp only [bump]
      split
      · exact ⟨ih h.1 _, h.2⟩
      · exact ⟨h.1, ih h.2 _⟩

theorem bump_value {v : Coeffs} {d : Nat} (h : v.Full d) (i : Nat) (w : Int)
    (hi : i < 2^d) (x : Nat → ℝ) :
    (v.bump i w).value x = v.value x + w*x i := by
  induction d generalizing v i x with
  | zero =>
    have hz : i = 0 := by simpa using hi
    subst i
    cases v with
    | split => contradiction
    | leaf => simp [bump,value,add_mul]
  | succ d ih =>
    cases v with
    | leaf => contradiction
    | split e o =>
      change e.Full d ∧ o.Full d at h
      rw [pow_succ] at hi
      have hd : i/2 < 2^d := by omega
      simp only [bump]
      split
      next he =>
        rw [value, value, ih h.1 _ hd]
        simp only [show 2*(i/2) = i by omega]
        ring
      next ho =>
        rw [value, value, ih h.2 _ hd]
        simp only [show 2*(i/2)+1 = i by omega]
        ring

theorem box_upper (v : Coeffs) (x : Nat → ℝ) (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    v.value x ≤ v.positiveSum := by
  induction v generalizing x with
  | leaf a =>
    simp only [value,positiveSum,Int.cast_max,Int.cast_zero]
    by_cases h : 0 ≤ (a:ℝ)
    · rw [max_eq_right h]
      exact mul_le_of_le_one_right h (hb _).2
    · rw [max_eq_left (le_of_not_ge h)]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hb _).1
  | split e o he ho =>
    simp only [value,positiveSum,Int.cast_add]
    exact add_le_add (he _ fun j => hb (2*j)) (ho _ fun j => hb (2*j+1))

end Coeffs
end MinimumOverlap.Certificate.Dual
