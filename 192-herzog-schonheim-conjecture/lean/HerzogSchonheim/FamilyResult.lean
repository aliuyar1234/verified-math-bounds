module

public import HerzogSchonheim.FamilyLarge

/-! # The marked price for every local partition at primes at least 29 -/

public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n p : ℕ}

set_option maxHeartbeats 30000000

variable (W : Family n p H g)
include W

theorem price (hN : ∀ V : Subgroup G, V.index = 7 → ¬V.Normal) : Local29 n H := by
  by_cases h : ∃ i, (H i).index = 8 ∧ HasSevenFactor (H i)
  · obtain ⟨i,hi,hf⟩ := h
    exact W.factor hi hf
  have hn := h
  by_cases h8 : ∃ i, (H i).index = 8
  · obtain ⟨i,hi⟩ := h8
    exact W.eight hi (fun hf => hn ⟨i,hi,hf⟩)
  push Not at h8
  apply W.upgrade
  by_cases h : ∃ i, (H i).index = 7
  · obtain ⟨i,hi⟩ := h
    exact W.seven hi
  push Not at h
  by_cases h9 : ∃ i, (H i).index = 9
  · obtain ⟨i,hi⟩ := h9
    exact W.nine hi (nine_active W.min hi)
  push Not at h9
  by_cases h10 : ∃ i, (H i).index = 10
  · obtain ⟨i,hi⟩ := h10
    by_cases ha : 7 ∣ (H i).normalCore.index
    · exact W.ten hi ha
    exact W.inactive_ten hi ha
  push Not at h10
  have absent (q : ℕ) (hq : q.Prime) (hl : 7 < q) (hu : q < 29) (i : ι) :
      (H i).index ≠ q := by
    intro he
    exact W.absent q hq hl hu (he ▸ W.order i)
  have hm' (i : ι) : 14 ≤ (H i).index := by
    have := W.lower i
    have := h i
    have := h8 i
    have := h9 i
    have := h10 i
    have := absent 11 (by decide) (by decide) (by decide) i
    have hh : (H i).index ≠ 12 := W.no_twelve
    have := absent 13 (by decide) (by decide) (by decide) i
    omega
  by_cases h14 : ∃ i, (H i).index = 14
  · obtain ⟨i,hi⟩ := h14
    exact W.fourteen hi hm'
  push Not at h14
  have hm (i : ι) : 15 ≤ (H i).index := by have := hm' i;have := h14 i;omega
  by_cases h15 : ∃ i, (H i).index = 15 ∧ 7 ∣ (H i).normalCore.index
  · obtain ⟨i,hi,ha⟩ := h15
    exact W.fifteen hi ha
  have hlow (ha : ∀ i, 7 ∣ (H i).normalCore.index) (i : ι) : (H i).index ≠ 15 :=
    fun h => h15 ⟨i,h,ha i⟩
  have hn : (∀ i, (H i).index ≠ 15) ∨ ∃ i, (H i).index < 29 ∧ ¬7 ∣ (H i).normalCore.index := by
    by_cases h : ∀ i, (H i).index ≠ 15
    · exact .inl h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact .inr ⟨i,by omega,fun he => h15 ⟨i,hi,he⟩⟩
  by_cases h16 : ∃ i, (H i).index = 16 ∧ 7 ∣ (H i).normalCore.index
  · obtain ⟨i,hi,ha⟩ := h16
    have hh : ∀ j, 7 ∣ (H j).normalCore.index := fun j => by
      by_cases h : i = j
      · exact h ▸ ha
      exact active_both W.min ha (by omega) (W.part.disjoint h)
    exact W.sixteen (fun j => by have := hlow hh j;have := hm j;omega) hi ha
  have no16 (ha : ∀ i, 7 ∣ (H i).normalCore.index) (i : ι) : (H i).index ≠ 16 :=
    fun h => h16 ⟨i,h,ha i⟩
  by_cases h18 : ∃ i, (H i).index = 18
  · obtain ⟨i,hi⟩ := h18
    have ha := W.active_eighteen hi
    have hh : ∀ j, 7 ∣ (H j).normalCore.index := fun j => by
      by_cases h : i = j
      · exact h ▸ ha
      exact active_both W.min ha (by omega) (W.part.disjoint h)
    refine W.eighteen ?_ hi
    intro j
    have := hlow hh j
    have := no16 hh j
    have := absent 17 (by decide) (by decide) (by decide) j
    have := hm j
    omega
  push Not at h18
  by_cases h20 : ∃ i, (H i).index = 20 ∧ 7 ∣ (H i).normalCore.index
  · obtain ⟨i,hi,ha⟩ := h20
    have hh : ∀ j, 7 ∣ (H j).normalCore.index := fun j => by
      by_cases h : i = j
      · exact h ▸ ha
      exact active_both W.min ha (by omega) (W.part.disjoint h)
    refine W.twenty ?_ hi ha
    intro j
    have := hlow hh j
    have := no16 hh j
    have := absent 17 (by decide) (by decide) (by decide) j
    have := h18 j
    have := absent 19 (by decide) (by decide) (by decide) j
    have := hm j
    omega
  exact W.tail hN hm h18 (fun h i => ⟨no16 h i,fun e => h20 ⟨i,e,h i⟩⟩) hn

end HerzogSchonheim.Exponents.Family
