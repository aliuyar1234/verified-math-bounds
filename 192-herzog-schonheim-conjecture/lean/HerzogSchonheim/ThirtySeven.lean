module

public import HerzogSchonheim.TwentyNine

/-! # Groups with five primes and a large prime divisor -/

@[expose] public section
namespace HerzogSchonheim
open Finset Exponents
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]

theorem five_37 (hn : (Nat.card G).primeFactors.card ≤ 5)
    {p : ℕ} (hmem : p ∈ (Nat.card G).primeFactors) (hl : 37 ≤ p)
    (hc : 2 ≤ Fintype.card ι) (H : ι → Subgroup G) (g : ι → G) (P : IsPartition H g) :
    Repeated H := five_29 hn hmem (by omega) hc H g P

def Below37 : Prop :=
  ∀ {A : Type u} [Group A] [Finite A] {J : Type v} [Fintype J], 2 ≤ Fintype.card J →
    ∀ (U : J → Subgroup A) (a : J → A), IsPartition U a →
      core U = ⊥ → (∀ i, 3 ≤ (U i).index) → Critical U a →
      ∀ p : ℕ, p.Prime → 11 ≤ p → p < 37 → (Nat.card A).primeFactors = {2,3,5,7,p} → Repeated U

theorem remaining_iff_below37 : RemainingCases.{u,v} ↔ Below37.{u,v} := by
  rw [remaining_iff_five]
  constructor
  · intro h A _ _ J _ hc U a P hbot hm hcrit p hp hl hu he
    exact h hc U a P hbot hm hcrit ⟨p,hp,hl,by omega,he⟩
  intro h A _ _ J _ hc U a P hbot hm hcrit hs
  obtain ⟨p,hp,hl,_,he⟩ := hs
  by_cases hu : p < 37
  · exact h hc U a P hbot hm hcrit p hp hl hu he
  exact five_37 hcrit.1.2.1 (p := p) (by rw [he];simp) (by omega) hc U a P

end HerzogSchonheim
