import Std

namespace FractionalChromatic

/-- Sum over the right endpoints 1 through j. -/
def sumTo {α : Type} [Zero α] [Add α] (f : Nat → α) : Nat → α
  | 0 => 0
  | j+1 => sumTo f j + f (j+1)

theorem sumTo_linear (f g : Nat → Rat) (u v : Rat) (j : Nat) :
    u * sumTo f j + v * sumTo g j = sumTo (fun i => u*f i + v*g i) j := by
  induction j with
  | zero => simp [sumTo]; grind
  | succ j ih => simp only [sumTo]; grind

theorem sumTo_congr {f g : Nat → Rat} {j : Nat} (h : ∀ i, 0 < i → i ≤ j → f i = g i) :
    sumTo f j = sumTo g j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [sumTo, sumTo, ih (fun i hp hle => h i hp (by omega)), h _ (by omega) (by omega)]

theorem sumTo_le {f g : Nat → Rat} {j : Nat} (h : ∀ i, 0 < i → i ≤ j → f i ≤ g i) :
    sumTo f j ≤ sumTo g j := by
  induction j with
  | zero => exact Rat.le_refl
  | succ j ih =>
    have prev := ih (fun i hi hj => h i hi (by omega))
    have step := h (j+1) (by omega) (by omega)
    simp only [sumTo]; grind

theorem sumTo_const (c : Rat) (j : Nat) : sumTo (fun _ => c) j = (j : Rat)*c := by
  induction j with
  | zero => simp [sumTo]
  | succ j ih => simp only [sumTo, ih, Rat.natCast_add]; grind

end FractionalChromatic
