module

public import HerzogSchonheim.InnerMixed
public import HerzogSchonheim.InnerPure

/-! # The inner estimate for all five remaining primes -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset Subgroup
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ}

set_option maxHeartbeats 1400000 in
theorem Inside.price_of_pure (W : Inside n p U g) (hs : NoPureTen G) : InnerPrice n U := by
  by_contra hn
  have hp := W.large
  have ha (i : ι) (hi : (U i).index < 8*p) : ¬p ∣ (U i).normalCore.index :=
    fun h => hn (W.one_active hi h)
  have h7 (i : ι) (hi : (U i).index < 8*p) : 7 ∣ (U i).normalCore.index := by
    by_contra h
    exact hn (W.pure hs (W.pure_of_missing (ha i hi) h))
  have hpr (i : ι) : ¬(U i).index.Prime := fun h => hn (W.prime_degree h)
  have h16 (i : ι) : 16 ≤ (U i).index := by
    have := W.lower i
    by_contra! h
    have he := h7 i (by omega)
    have hq : (U i).index ≠ 11 ∧ (U i).index ≠ 13 := by
      constructor <;> intro e <;> apply hpr i <;> rw [e] <;> decide
    rcases (by omega : (U i).index = 8 ∨ (U i).index = 9 ∨ (U i).index = 10 ∨
      (U i).index = 12 ∨ (U i).index = 14 ∨ (U i).index = 15) with h|h|h|h|h|h
    · exact hn (W.eight h)
    · exact hn (W.nine h)
    · exact hn (W.ten h he)
    · exact hn (W.twelve h)
    · exact hn (W.fourteen h (ha i (by omega)))
    exact hn (W.fifteen h he)
  have h18 (i : ι) : 18 ≤ (U i).index := by
    have hq : (U i).index ≠ 17 := fun h => hpr i (by rw [h];decide)
    have := h16 i
    by_contra! h
    exact hn (W.sixteen (i := i) (by omega) (h7 i (by omega)) h16)
  have h20 (i : ι) : 20 ≤ (U i).index := by
    have hq : (U i).index ≠ 19 := fun h => hpr i (by rw [h];decide)
    have := h18 i
    by_contra! h
    exact hn (W.eighteen (i := i) (by omega) (ha i (by omega)) (h7 i (by omega)) h18)
  have hm (i : ι) : 21 ≤ (U i).index := by
    have := h20 i
    by_contra! h
    exact hn (W.twenty (i := i) (by omega) (ha i (by omega)) (h7 i (by omega)) h20)
  have ho (i : ι) : (U i).index ≠ 24 := fun e =>
    hn (W.twenty_four e (ha i (by omega)) (h7 i (by omega)) hm)
  by_cases hh : ∃ i, (U i).index < 8*p
  · obtain ⟨i,hi⟩ := hh
    exact hn (W.mixed (ha i hi) hm ho)
  exact hn (W.active (fun i hi => (hh ⟨i,hi⟩).elim))

theorem inner_estimate : InnerEstimate.{u,v} := by
  intro V _ _ J H _ n p h hl hh hm I _ U g P ha
  have W : Inside n p U g := ⟨hl,H.card_subgroup_dvd_card.trans h.hd,hm,P,ha⟩
  exact W.price_of_pure (fun A hs ha => hh.no_ten h hm A hs ha)

theorem remaining_of_two (hi : IncidencePrice) (hp : PackingEstimate.{u,v}) :
    RemainingCases.{u,v} :=
  remaining_from_three hi hp inner_estimate

end HerzogSchonheim.Exponents
