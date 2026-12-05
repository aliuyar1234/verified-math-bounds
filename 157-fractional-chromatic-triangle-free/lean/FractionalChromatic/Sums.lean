import FractionalChromatic.Graph

namespace FractionalChromatic

def sumL (l : List α) (f : α → Rat) : Rat := (l.map f).sum
def vsum (f : Fin n → Rat) := sumL (List.finRange n) f

@[simp] theorem sumL_nil (f : α → Rat) : sumL [] f = 0 := rfl
@[simp] theorem sumL_cons (x : α) (l : List α) (f : α → Rat) :
    sumL (x::l) f = f x + sumL l f := rfl

theorem sumL_congr {f g : α → Rat} (l : List α) (h : ∀ i ∈ l, f i = g i) :
    sumL l f = sumL l g := by rw [sumL, sumL, List.map_congr_left h]

theorem sumL_add (l : List α) (f g : α → Rat) :
    sumL l (fun i => f i + g i) = sumL l f + sumL l g := by
  induction l with
  | nil => simp; grind
  | cons i l ih => simp [ih]; grind

theorem sumL_mul (l : List α) (k : Rat) (f : α → Rat) :
    sumL l (fun i => k*f i) = k*sumL l f := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]; grind

theorem sumL_const (l : List α) (c : Rat) : sumL l (fun _ => c) = (l.length : Rat)*c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; grind

theorem sumL_le {f g : α → Rat} (l : List α) (h : ∀ i ∈ l, f i ≤ g i) :
    sumL l f ≤ sumL l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun i hi => h i (by simp [hi]))
    simp; grind

theorem sumL_nonneg {f : α → Rat} (l : List α) (h : ∀ i ∈ l, 0 ≤ f i) : 0 ≤ sumL l f := by
  have H := sumL_le (f := fun _ => 0) l h
  simpa only [sumL_const, Rat.mul_zero] using H

theorem sumL_swap (l : List α) (k : List β) (f : α → β → Rat) :
    sumL l (fun i => sumL k (f i)) = sumL k (fun j => sumL l (fun i => f i j)) := by
  induction l with
  | nil => simp [sumL_const]
  | cons a l ih =>
    simp only [sumL_cons, sumL_add, ih]

theorem sumL_filter (l : List α) (p : α → Bool) (f : α → Rat) :
    sumL (l.filter p) f = sumL l (fun i => if p i then f i else 0) := by
  induction l with
  | nil => rfl
  | cons i l ih => cases h : p i <;> simp [h, ih] <;> grind

theorem sumL_single [DecidableEq α] (l : List α) (hl : l.Nodup) (x : α) (f : α → Rat) :
    sumL l (fun i => if i = x then f i else 0) = if x ∈ l then f x else 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have ⟨hne, hn⟩ := List.nodup_cons.mp hl
    by_cases h : i = x
    · subst i; simp [ih hn, hne]; grind
    · simp [ih hn, h, Ne.symm h]; grind

theorem vsum_single (x : Fin n) (f : Fin n → Rat) :
    vsum (fun i => if i = x then f i else 0) = f x := by
  simp [vsum, sumL_single _ (List.nodup_finRange _)]

theorem sumL_count (l : List α) (p : α → Bool) :
    sumL l (fun i => if p i then 1 else 0) = (l.countP p : Rat) := by
  induction l with
  | nil => simp
  | cons i l ih => cases hp : p i <;> simp [hp, ih] <;> grind

end FractionalChromatic
