module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section

/-!
# Herzog–Schönheim for five primes

All families are indexed, so two occurrences of the same subgroup count as
different parts. The quantifiers impose no restriction on the powers of the
primes, on the number of parts, or on a composition series.
-/

namespace HerzogSchonheim

open scoped Pointwise

universe u v
variable {G : Type u} [Group G] {ι : Type v}

/-- Each element belongs to exactly one left coset. -/
def IsPartition (H : ι → Subgroup G) (g : ι → G) : Prop :=
  ∀ x : G, ∃! i, x ∈ g i • (H i : Set G)

/-- The subgroup indices coincide at two different positions. -/
def Repeated (H : ι → Subgroup G) : Prop :=
  ∃ i j : ι, i ≠ j ∧ (H i).index = (H j).index

/-- The kernel common to the actions on all the coset spaces. -/
def core (H : ι → Subgroup G) : Subgroup G :=
  ⨅ i, (H i).normalCore

instance core_normal (H : ι → Subgroup G) : (core H).Normal :=
  Subgroup.normal_iInf_normal fun _ => inferInstance

/-- Finite-group statement with a parameter for the prime bound. -/
def FiniteHS (n : ℕ) : Prop :=
  ∀ {G : Type u} [Group G] [Finite G], (Nat.card G).primeFactors.card ≤ n →
    ∀ {ι : Type v} [Fintype ι], 2 ≤ Fintype.card ι →
      ∀ (H : ι → Subgroup G) (g : ι → G), IsPartition H g → Repeated H

/-- Theorem 94. -/
def Theorem94 : Prop := FiniteHS.{u,v} 5

/-- Corollary 94.1. The ambient group can be infinite. -/
def Corollary941 : Prop :=
  ∀ {G : Type u} [Group G] {ι : Type v} [Fintype ι], 2 ≤ Fintype.card ι →
    ∀ (H : ι → Subgroup G) (g : ι → G), IsPartition H g →
      Function.Injective (fun i => (H i).index) →
      Finite (G ⧸ core H) ∧ 6 ≤ (Nat.card (G ⧸ core H)).primeFactors.card

end HerzogSchonheim
