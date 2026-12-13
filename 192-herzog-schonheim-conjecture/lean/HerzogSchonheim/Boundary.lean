module

public import HerzogSchonheim.Sharp
import Mathlib.Tactic.Linarith

/-! # Exact boundary of the current reduction -/

@[expose] public section
namespace HerzogSchonheim

universe u v
variable {G : Type u} [Group G] {ι : Type v} {H : ι → Subgroup G} {g : ι → G}

/-- Prime patterns left by the checked estimates. This is a necessary
condition on a counterexample of order supported on at most five primes. -/
def RemainingOrder (n : ℕ) : Prop :=
  4 ≤ n.primeFactors.card ∧ n.primeFactors.card ≤ 5 ∧ 6 ∣ n ∧
  15 * n.totient < 4 * n ∧
  (5 ∣ n ∨ 7 ∣ n ∨ n.primeFactors = {2,3,11,13,17} ∨ n.primeFactors = {2,3,11,13,19})

/-- The outstanding assertion uses the original, unrestricted exponents. -/
def RemainingCases : Prop :=
  ∀ {A : Type u} [Group A] [Finite A], RemainingOrder (Nat.card A) →
    ∀ {J : Type v} [Fintype J], 2 ≤ Fintype.card J →
      ∀ (U : J → Subgroup A) (a : J → A), IsPartition U a →
        core U = ⊥ → (∀ i, 3 ≤ (U i).index) → Repeated U

theorem core_descends_to_bot (H : ι → Subgroup G) :
    core (fun i => (H i).map (QuotientGroup.mk' (core H))) = ⊥ := by
  let f := QuotientGroup.mk' (core H)
  let N := core (fun i => (H i).map f)
  apply (Subgroup.comap_eq_ker_of_surjective (QuotientGroup.mk'_surjective (core H))).mp
  change N.comap f = f.ker
  apply le_antisymm _ (f.ker_le_comap N)
  have he : f.ker = core H := QuotientGroup.ker_mk' _
  rw [he]
  refine le_iInf fun i => Subgroup.normal_le_normalCore.mpr ?_
  have h := Subgroup.comap_mono (f := f) (core_le (fun i => (H i).map f) i)
  rwa [Subgroup.comap_map_eq_self (show f.ker ≤ H i by rw [he]; exact core_le _ _)] at h

theorem IsPartition.remaining [Finite G] [Fintype ι] (P : IsPartition H g)
    (hc : 2 ≤ Fintype.card ι) (hi : Function.Injective (fun i => (H i).index))
    (hn : (Nat.card G).primeFactors.card ≤ 5) : RemainingOrder (Nat.card G) := by
  have he := repeated_iff.not.mpr (not_not.mpr hi)
  have h4 : 4 ≤ (Nat.card G).primeFactors.card :=
    lt_of_not_ge (fun h => he (three_primes h hc H g P))
  have h2 : 2 ∣ Nat.card G := by
    by_contra ht
    exact he (odd_five_primes ht hn hc H g P)
  have h3 : 3 ∣ Nat.card G := by
    by_contra ht
    exact he (five_primes_without_three ht hn hc H g P)
  have h6 : 6 ∣ Nat.card G := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  have hr : rate (Nat.card G) < 4 / 15 :=
    lt_of_not_ge (fun h => he (repetition_of_six_rate h6 h hc P))
  have hφ : 15 * (Nat.card G).totient < 4 * Nat.card G := by
    have hu := mul_lt_mul_of_pos_left hr (Nat.cast_pos.mpr Nat.card_pos : (0 : ℚ) < Nat.card G)
    rw [← totient_rate] at hu
    have hu' : 15 * ((Nat.card G).totient : ℚ) < 4 * Nat.card G := by linarith
    exact_mod_cast hu'
  refine ⟨h4, hn, h6, hφ, ?_⟩
  by_cases h5 : 5 ∣ Nat.card G
  · exact .inl h5
  by_cases h7 : 7 ∣ Nat.card G
  · exact .inr (.inl h7)
  exact .inr (.inr (rare_tail Nat.card_pos h6 hn hr h5 h7))

theorem IsPartition.quotient_alternatives [Fintype ι] (P : IsPartition H g)
    (hc : 2 ≤ Fintype.card ι) (hi : Function.Injective (fun i => (H i).index)) :
    Finite (G ⧸ core H) ∧ (6 ≤ (Nat.card (G ⧸ core H)).primeFactors.card ∨
      RemainingOrder (Nat.card (G ⧸ core H))) := by
  have hq := P.finite_core
  refine ⟨hq, ?_⟩
  by_cases h : (Nat.card (G ⧸ core H)).primeFactors.card ≤ 5
  · obtain ⟨pq, he⟩ := P.descend _ (core_le H)
    exact .inr (pq.remaining hc (fun i j e => hi ((he i).symm.trans (e.trans (he j)))) h)
  · exact .inl (by omega)

/-- Neither an index-two part nor a common normal subgroup needs to be
considered in the remaining four- and five-prime cases. -/
theorem theorem94_iff_remaining : Theorem94.{u,v} ↔ RemainingCases.{u,v} := by
  constructor
  · intro ht A _ _ hn J _ hc U a P _ _
    exact ht hn.2.1 hc U a P
  · intro ht G _ _ hn ι _ hc H g P
    refine of_no_index_two (fun n => n.primeFactors.card ≤ 5)
      (fun h hn' hm => (Finset.card_le_card (Nat.primeFactors_mono h hn'.ne')).trans hm) ?_ hn hc P
    intro A _ _ ha J _ hk U a p hi hm
    obtain ⟨pq, he⟩ := p.descend _ (core_le U)
    have hq : (Nat.card (A ⧸ core U)).primeFactors.card ≤ 5 := by
      have hd : Nat.card (A ⧸ core U) ∣ Nat.card A := (core U).index_dvd_card
      exact (Finset.card_le_card (Nat.primeFactors_mono hd Nat.card_pos.ne')).trans ha
    have hinj : Function.Injective (fun i => ((U i).map (QuotientGroup.mk' (core U))).index) :=
      fun i j e => hi ((he i).symm.trans (e.trans (he j)))
    have hr := pq.remaining hk hinj hq
    have contradiction := ht hr hk _ _ pq (core_descends_to_bot U)
      (fun i => (hm i).trans_eq (he i).symm)
    exact (repeated_iff.mp contradiction) hinj

end HerzogSchonheim
