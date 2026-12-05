import Init

namespace Domination

def sumOver (l : List α) (f : α → Nat) := (l.map f).sum

@[simp] theorem sumOver_nil (f : α → Nat) : sumOver [] f = 0 := rfl
@[simp] theorem sumOver_cons (x : α) (l : List α) (f : α → Nat) :
    sumOver (x::l) f = f x + sumOver l f := rfl

theorem sumOver_congr {f g : α → Nat} (l : List α) (h : ∀ a ∈ l, f a = g a) :
    sumOver l f = sumOver l g := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [sumOver_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem sumOver_le {f g : α → Nat} (l : List α) (h : ∀ a ∈ l, f a ≤ g a) :
    sumOver l f ≤ sumOver l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a as ih => exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem sumOver_add (l : List α) (f g : α → Nat) :
    sumOver l (fun x => f x + g x) = sumOver l f + sumOver l g := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [sumOver_cons, ih]; omega

theorem sumOver_mul (l : List α) (c : Nat) (f : α → Nat) :
    sumOver l (fun x => c * f x) = c * sumOver l f := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih, Nat.mul_add]

theorem sumOver_const (l : List α) (c : Nat) : sumOver l (fun _ => c) = c*l.length := by
  induction l with
  | nil => simp
  | cons a as ih => simp [Nat.mul_add, ih, Nat.add_comm]

theorem sumOver_filter (l : List α) (p : α → Bool) (f : α → Nat) :
    sumOver (l.filter p) f = sumOver l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons a as ih => cases h : p a <;> simp [h, ih]

theorem sumOver_swap (l : List α) (s : List β) (f : α → β → Nat) :
    sumOver l (fun x => sumOver s (f x)) = sumOver s (fun y => sumOver l (f · y)) := by
  induction l with
  | nil => simp [sumOver_const]
  | cons a as ih => simp [ih, sumOver_add]

/-- At least one outcome costs no more than the proposed rational budget. -/
theorem exists_affordable {l : List α} (hl : l ≠ []) (f : α → Nat) (T F : Nat)
    (h : T * sumOver l f ≤ F * l.length) : ∃ a ∈ l, T * f a ≤ F := by
  apply Classical.byContradiction
  intro hn
  have ha (a) (ha : a ∈ l) : F+1 ≤ T*f a := by
    by_cases h : T*f a ≤ F
    · exact False.elim (hn ⟨a,ha,h⟩)
    · omega
  have he := sumOver_le (f := fun _ => F+1) (g := fun a => T*f a) l ha
  rw [sumOver_const, sumOver_mul, Nat.add_mul, Nat.one_mul] at he
  have := List.length_pos_iff.mpr hl
  omega

end Domination
