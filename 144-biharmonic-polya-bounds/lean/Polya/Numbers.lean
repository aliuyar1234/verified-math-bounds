import Polya.DualCalc
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases

namespace Polya.Dual

def massScale : ℚ := 10^12

def cellVolume (s : Spec) (k h : ℕ) : ℚ :=
  let step : ℚ := (stepNum s false : ℚ)/stepDen s false
  2*step*((k:ℚ)*step/6 + step*(h+1)/42)

def finiteCap (s : Spec) (k : ℕ) : ℚ :=
  let a : ℚ := k*(stepNum s false:ℚ)/stepDen s false
  if a ≤ 1 then 1 else 1/a^4

def den (s : Spec) (tail : Bool) : ℚ := (denominator (stepDen s tail) : ℚ)

def finiteCost {s base k} (w : Cell s base false k) : ℚ :=
  (∑ h : Fin 6, ((w.residual h:ℚ)*finiteCap s k+(w.constant h:ℚ))*cellVolume s k h)/den s false

def six {α : Type*} (a b c d e f : α) (h : Fin 6) : α :=
  match h.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

theorem six_checks {P : Fin 6 → Prop} (a : P 0) (b : P 1) (c : P 2)
    (d : P 3) (e : P 4) (f : P 5) : ∀ h, P h := by
  intro h; fin_cases h <;> assumption

end Polya.Dual
