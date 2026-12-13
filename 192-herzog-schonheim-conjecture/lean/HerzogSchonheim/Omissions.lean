module

public import HerzogSchonheim.TailTree

/-! # The three omission patterns for the even tail -/

public section
namespace HerzogSchonheim.Exponents.SevenData
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} (W : SevenData n H g)
include W

omit [Fintype ι] in
theorem exclusions (ha : ∀ i, 7 ∣ (H i).normalCore.index) :
    (∀ i, (H i).index ∉ [16,18]) ∨ (∀ i, (H i).index ∉ [16,20,50]) ∨
      (∀ i, (H i).index ∉ [18,20]) := by
  have hh (i j : ι) (h : ((H j).index = 18 ∧ (H i).index = 16) ∨
      ((H j).index = 20 ∧ ((H i).index = 16 ∨ (H i).index = 18))) : False := by
    obtain ⟨C,hC,hi⟩ := W.pair_blocks (B := H j) (by omega) (ha _)
    have he : i ≠ j := by intro e;subst j;omega
    exact no_pair_orbit W.min (by omega) (ha i) (active_pair_blocks hC hi (ha j)) hC hi
      (W.part.disjoint he)
  by_cases h : ∃ i, (H i).index = 18
  · obtain ⟨i,hi⟩ := h
    right;left
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with hj | hj | hj
    · exact hh j i (.inl ⟨hi,hj⟩)
    · exact hh i j (.inr ⟨hj,.inr hi⟩)
    obtain ⟨C,hC,hc⟩ := W.pair_blocks (.inl hi) (ha _)
    exact eighteen_fifty W.min hi hj (ha i) hC hc (W.part.disjoint (by intro e;subst j;omega))
  push Not at h
  by_cases h' : ∃ i, (H i).index = 16
  · obtain ⟨i,hi⟩ := h'
    right;right
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    exact hh i j (.inr ⟨hj.resolve_left (h _),.inl hi⟩)
  push Not at h'
  left
  intro i
  simp [h i,h' i]

omit [Finite G] [Fintype ι] in
theorem smooth_seven (ha : ¬∀ i, 7 ∣ (H i).normalCore.index)
    (j : ι) (t : ℕ) (ht : (H j).index = 7*t) : ByList highList t := by
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  have hij : i ≠ j := by
    intro e
    subst j
    exact hi ((show 7 ∣ (H i).index from ⟨_,ht⟩).trans (index_dvd_of_le (H i).normalCore_le))
  let B := H j ⊔ (H i).normalCore
  have hd := project_disjoint (W.part.disjoint hij)
  have hn : B ≠ ⊤ := by
    intro he
    exact Set.disjoint_left.mp hd (mem_own H g i)
      (by change g i ∈ g j • (B : Set G);rw [he,mem_leftCoset_iff];trivial)
  have hk : ¬7 ∣ B.index := fun h => hi (h.trans (index_dvd_of_le le_sup_right))
  have hl : 8 ≤ B.index := by have := W.min _ hn;omega
  have hs : Smooth235 B.index := by
    intro q hq hqd
    have := W.primes _ hq (hqd.trans (B.index_dvd_card.trans W.div))
    exact this.imp_right fun h => h.imp_right fun h => h.resolve_right fun he => hk (he ▸ hqd)
  have hu : B.index ∣ (H j).index := index_dvd_of_le le_sup_left
  rw [ht] at hu
  obtain ⟨a,ha,hh⟩ := hs.high hl
  exact ⟨a,ha,hh.trans (((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hk).symm.dvd_of_dvd_mul_left hu)⟩

end HerzogSchonheim.Exponents.SevenData
