import Std
import Lean.Elab.Tactic

namespace ShortestCycleCover

def total (xs : List α) (f : α → Rat) : Rat :=
  (xs.map f).sum

@[simp] theorem total_nil (f : α → Rat) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (xs : List α) (f : α → Rat) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_mono {xs : List α} {f g : α → Rat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    simp only [total_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    grind

theorem total_add (xs : List α) (f g : α → Rat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp only [total_nil]; grind
  | cons a xs ih => simp only [total_cons, ih]; grind

theorem total_scale (xs : List α) (c : Rat) (f : α → Rat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp only [total_nil]; grind
  | cons a xs ih => simp only [total_cons, ih]; grind

theorem total_const (xs : List α) (c : Rat) :
    total xs (fun _ => c) = (xs.length : Rat) * c := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [total_cons, List.length_cons, ih]; push_cast; grind

structure Distribution (α : Type) where
  outcomes : List α
  weight : α → Rat
  nonnegative : ∀ x ∈ outcomes, 0 ≤ weight x
  normalized : total outcomes weight = 1

namespace Distribution

def mean (d : Distribution α) (f : α → Rat) : Rat :=
  total d.outcomes (fun x => d.weight x * f x)

theorem mono (d : Distribution α) {f g : α → Rat}
    (h : ∀ x ∈ d.outcomes, f x ≤ g x) : d.mean f ≤ d.mean g := by
  apply total_mono
  intro x hx
  exact Rat.mul_le_mul_of_nonneg_left (h x hx) (d.nonnegative x hx)

@[simp] theorem const (d : Distribution α) (c : Rat) : d.mean (fun _ => c) = c := by
  unfold mean
  simp only [Rat.mul_comm (d.weight _) c]
  rw [total_scale, d.normalized]; simp

theorem add (d : Distribution α) (f g : α → Rat) :
    d.mean (fun x => f x + g x) = d.mean f + d.mean g := by
  unfold mean
  simp only [Rat.mul_add]
  exact total_add _ _ _

theorem scale (d : Distribution α) (c : Rat) (f : α → Rat) :
    d.mean (fun x => c * f x) = c * d.mean f := by
  unfold mean
  have he (x : α) : d.weight x * (c * f x) = c * (d.weight x * f x) := by grind
  simp only [he, total_scale]

theorem sum (d : Distribution α) (xs : List β) (f : β → α → Rat) :
    d.mean (fun x => total xs (fun b => f b x)) = total xs (fun b => d.mean (f b)) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [total_cons, add, ih]

end Distribution

theorem cube_lt_eight_pow_two (k : Nat) : k^3 < 8 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases small : k < 4
    · have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h with h | h | h | h <;> subst k <;> decide
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k-4, by omega⟩
      have ratio (t : Nat) : (t+4+1)^3 ≤ 2*(t+4)^3 := by grind
      rw [Nat.pow_succ 2]
      have := ratio j
      omega

end ShortestCycleCover
