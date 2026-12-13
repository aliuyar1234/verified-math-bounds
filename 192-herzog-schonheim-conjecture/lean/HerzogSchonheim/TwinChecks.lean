module

public import HerzogSchonheim.Twin

/-! # Conditions on generators of the two-prime layers -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical

def Branches (m : ℕ) (R L : List ℕ) :=
  ∀ i ∈ R, 0 < i ∧ branch L [] [2,3,5] m 7 i = true

noncomputable instance (m : ℕ) (R L : List ℕ) : Decidable (Branches m R L) := by
  unfold Branches
  infer_instance

def SmallCheck (m : ℕ) (R L U : List ℕ) :=
  Branches m R L ∧ Layers L U U [] (1/11) (1/13)

noncomputable instance (m : ℕ) (R L U : List ℕ) : Decidable (SmallCheck m R L U) := by
  unfold SmallCheck
  infer_instance

def TailCheck (R L M U : List ℕ) :=
  Branches 23 R L ∧ Layers L M U U (1/11) (1/13) ∧ Layers L U U [] (1/13) (1/17) ∧
  ∀ i ∈ U, ByList M i ∨ (i ≤ 2 ∧ ∀ q ∈ [2,3,5], ByList M (q*i))

noncomputable instance (R L M U : List ℕ) : Decidable (TailCheck R L M U) := by
  unfold TailCheck
  infer_instance

end HerzogSchonheim.Exponents
