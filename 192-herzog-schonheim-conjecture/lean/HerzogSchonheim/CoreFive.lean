module

public import HerzogSchonheim.WithoutSeven
public import HerzogSchonheim.Critical

/-! # Exact prime supports left after Theorems 49 and 53 -/

@[expose] public section
namespace HerzogSchonheim
open Finset
universe u v
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι] {H : ι → Subgroup G} {g : ι → G}

def CoreSupport (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p < 16900 ∧ m.primeFactors = {2,3,5,7,p}

theorem IsPartition.core_support [Finite G] (P : IsPartition H g) (hc : 2 ≤ Fintype.card ι)
    (hi : Function.Injective fun i => (H i).index) (hn : (Nat.card G).primeFactors.card ≤ 5)
    (hcore : core H = ⊥) : CoreSupport (Nat.card G) := by
  have h4 : 4 < (Nat.card G).primeFactors.card :=
    lt_of_not_ge (fun h => repeated_iff.mp (four_primes h hc H g P) hi)
  have h210 : 210 ∣ Nat.card G := by
    by_contra h
    exact repeated_iff.mp (five_without_210 hn h hc H g P) hi
  let S : Finset ℕ := {2,3,5,7}
  have hh : S ⊆ (Nat.card G).primeFactors := by
    have hu : ∀ q ∈ S, q.Prime ∧ q ∣ 210 := by unfold S;decide
    exact fun q h => (hu _ h).1.mem_primeFactors ((hu _ h).2.trans h210) Nat.card_pos.ne'
  have he : S.card = 4 := by unfold S;decide
  obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp (show ¬((Nat.card G).primeFactors : Set ℕ) ⊆ S from
    fun h => h4.not_ge ((card_le_card (show (Nat.card G).primeFactors ⊆ S from h)).trans_eq he))
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hl : 11 ≤ p := by
    by_contra! h
    exact hp' ((by unfold S;decide : ∀ i ∈ range 11, Nat.Prime i → i ∈ S) _
      (mem_range.mpr h) hpr)
  have hmem : p ∉ S := hp'
  have ht := eq_of_subset_of_card_le (insert_subset (show p ∈ (Nat.card G).primeFactors from hp) hh)
    (hn.trans (by rw [card_insert_of_notMem hmem,he]))
  refine ⟨p,hpr,hl,P.prime_cap hc hi hn hcore p hp,ht.symm.trans ?_⟩
  ext i
  simp [S]
  tauto

theorem IsPartition.quotient_support (P : IsPartition H g) (hc : 2 ≤ Fintype.card ι)
    (hi : Function.Injective fun i => (H i).index) :
    Finite (G ⧸ core H) ∧ (6 ≤ (Nat.card (G ⧸ core H)).primeFactors.card ∨
      CoreSupport (Nat.card (G ⧸ core H))) := by
  have hq := P.finite_core
  refine ⟨hq,?_⟩
  by_cases hn : (Nat.card (G ⧸ core H)).primeFactors.card ≤ 5
  · obtain ⟨pq,he⟩ := P.descend _ (core_le H)
    exact .inr (pq.core_support hc (fun i j e => hi ((he i).symm.trans (e.trans (he j))))
      hn (core_descends_to_bot H))
  exact .inl (by omega)

def FiveCases : Prop :=
  ∀ {A : Type u} [Group A] [Finite A] {J : Type v} [Fintype J], 2 ≤ Fintype.card J →
    ∀ (U : J → Subgroup A) (a : J → A), IsPartition U a →
      core U = ⊥ → (∀ i, 3 ≤ (U i).index) → Critical U a → CoreSupport (Nat.card A) → Repeated U

theorem remaining_iff_five : RemainingCases.{u,v} ↔ FiveCases.{u,v} := by
  rw [remaining_iff_critical]
  constructor
  · intro h A _ _ J _ hc U a P hbot hm hcrit _
    exact h hc U a P hbot hm hcrit
  intro h A _ _ J _ hc U a P hbot hm hcrit
  exact repeated_iff.mpr fun hi => repeated_iff.mp (h hc U a P hbot hm hcrit
    (P.core_support hc hi hcrit.1.2.1 hbot)) hi

end HerzogSchonheim
