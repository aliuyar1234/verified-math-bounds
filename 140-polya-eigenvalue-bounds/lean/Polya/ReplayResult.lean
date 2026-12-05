import Polya.GramReplay

namespace Polya.GramReplay
open Polya.Bernstein

def Accepted (m : Model) (lim : Limits) (segments : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∃ (g : Geometry) (f : List Factors),
    shellOK m.globalBasis.scale m.localBasis.scale lim k g (shell m (orderForms m) g f)
      (segments[2*k]?.getD (0,0)) (segments[2*k+1]?.getD (0,0)) = true

/-- A contiguous sequence of accepted shells. The right endpoint is exclusive. -/
inductive CheckedRange (m : Model) (lim : Limits) (segments : List (ℕ × ℕ)) : ℕ → ℕ → Prop
  | one {k} : Accepted m lim segments k → CheckedRange m lim segments k (k+1)
  | join {i j k} : CheckedRange m lim segments i j → CheckedRange m lim segments j k →
      CheckedRange m lim segments i k

theorem CheckedRange.all {m lim segments i j} (r : CheckedRange m lim segments i j)
    (k : ℕ) (hk : i ≤ k) (hk' : k < j) : Accepted m lim segments k := by
  induction r with
  | one h => have : k = _ := Nat.le_antisymm (Nat.le_of_lt_succ hk') hk; subst k; exact h
  | @join i j l h₁ h₂ ih₁ ih₂ =>
    by_cases h : k < j
    · exact ih₁ hk h
    · exact ih₂ (Nat.le_of_not_gt h) hk'

end Polya.GramReplay
