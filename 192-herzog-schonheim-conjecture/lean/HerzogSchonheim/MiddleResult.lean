module

public import HerzogSchonheim.MiddleSmall
public import HerzogSchonheim.MiddleDegrees
public import HerzogSchonheim.MiddleCut
public import HerzogSchonheim.MiddleTail

/-! # The packing estimate on each fiber, including the empty packing -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle
open Finset Subgroup Table
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ} {β : ℚ}

namespace Packing
variable (W : Packing n p U g β)
include W

theorem ordinary (hf : ∀ i, (U i).index = 8 → ¬HasSevenFactor (U i)) : Price n U β := by
  by_cases h : ∀ i, 7 ∣ (U i).normalCore.index
  swap
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact W.pure hi
  by_cases h7 : ∃ i, (U i).index = 7
  · obtain ⟨i,hi⟩ := h7
    exact W.seven hi
  push Not at h7
  by_cases h8 : ∃ i, (U i).index = 8
  · obtain ⟨i,hi⟩ := h8
    exact W.eight hi (hf i hi)
  push Not at h8
  by_cases h9 : ∃ i, (U i).index = 9
  · obtain ⟨i,hi⟩ := h9
    apply W.basic exact_nine
    intro j
    by_cases e : i = j
    · subst j;exact ⟨9,by simp,by rw [hi]⟩
    simpa [ByList,or_and_right,exists_or] using nine_partner hi (h i) (W.disjoint e)
  push Not at h9
  by_cases h10 : ∃ i, (U i).index = 10
  · obtain ⟨i,hi⟩ := h10
    apply W.basic exact_ten
    intro j
    by_cases e : i = j
    · subst j;exact ⟨10,by simp,by rw [hi]⟩
    have := ten_partner hi (h i) (W.disjoint e)
    simp [ByList,or_and_right,exists_or]
    tauto
  push Not at h10
  have hp (q : ℕ) (hq : q.Prime) (hl : 7 < q) (i : ι) : (U i).index ≠ q := by
    intro e
    exact W.missing i hq hl ((dvd_of_eq e.symm).trans (index_dvd_of_le (U i).normalCore_le))
  have hm (i : ι) : 14 ≤ (U i).index := by
    have := W.lower i
    have := h7 i
    have := h8 i
    have := h9 i
    have := h10 i
    have := hp 11 (by decide) (by decide) i
    have := hp 13 (by decide) (by decide) i
    have h12 : (U i).index ≠ 12 := fun he =>
      W.missing i (by decide) (by decide) (twelve_eleven W.low he)
    omega
  by_cases h14 : ∃ i, (U i).index = 14
  · obtain ⟨i,hi⟩ := h14
    exact W.fourteen hm hi
  push Not at h14
  by_cases h15 : ∃ i, (U i).index = 15
  · obtain ⟨i,hi⟩ := h15
    apply W.basic exact_fifteen
    intro j
    by_cases e : i = j
    · subst j;exact ⟨15,by simp,by rw [hi]⟩
    simpa [ByList,or_and_right,exists_or] using fifteen_partner W.low hi (h i) (W.disjoint e)
  push Not at h15
  have h16 (i : ι) : 16 ≤ (U i).index := by have := hm i;have := h14 i;have := h15 i;omega
  by_cases ha : ∃ i, (U i).index = 16
  · obtain ⟨i,hi⟩ := ha
    exact W.sixteen hi (h i) h16
  push Not at ha
  have h18 (i : ι) : 18 ≤ (U i).index := by
    have := h16 i;have := ha i;have := hp 17 (by decide) (by decide) i;omega
  by_cases hb : ∃ i, (U i).index = 18
  · obtain ⟨i,hi⟩ := hb
    exact W.eighteen hi (h i) h18
  push Not at hb
  have h20 (i : ι) : 20 ≤ (U i).index := by
    have := h18 i;have := hb i;have := hp 19 (by decide) (by decide) i;omega
  by_cases hc : ∃ i, (U i).index = 20
  · obtain ⟨i,hi⟩ := hc
    exact W.twenty hi (h i) h20
  push Not at hc
  exact W.tail (fun i => by have := h20 i;have := hc i;omega) h

theorem price :
    let a := ∃ i, (U i).index = 8 ∧ HasSevenFactor (U i)
    density (theta n) (indices U univ) id + 3/4 * density (theta n) (indices U (marked U)) id +
      83/1000 * (8/35) * saving a ≤ 6/35 * (1 + 3/4*β) := by
  intro a
  by_cases ha : a
  · rw [saving,ite_eq_left ha]
    obtain ⟨i,hi,hf⟩ := ha
    have hh := W.affine hi hf
    unfold Price Cost ceiling at hh
    simp only [ite_true] at hh
    linarith
  rw [saving,ite_eq_right ha]
  have hh := W.ordinary (fun i hi hf => ha ⟨i,hi,hf⟩)
  unfold Price Cost ceiling at hh
  simp only [Bool.false_eq_true,ite_false] at hh
  linarith

end Packing
end HerzogSchonheim.Exponents.Middle

