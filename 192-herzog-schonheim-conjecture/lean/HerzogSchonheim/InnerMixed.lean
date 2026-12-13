module

public import HerzogSchonheim.Coarse11
public import HerzogSchonheim.Coarse11b
public import HerzogSchonheim.Coarse13
public import HerzogSchonheim.Coarse17
public import HerzogSchonheim.Coarse19
public import HerzogSchonheim.Coarse23

/-! # The mixed inner estimate from degree twenty-one upwards -/

public section
namespace HerzogSchonheim.Exponents.Inside
open Finset Subgroup Table
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ}

omit [Fintype ι] in
theorem proj_twelve (W : Inside n p U g) {i : ι} (hi : ¬p ∣ (U i).normalCore.index)
    (j : ι) : (U j ⊔ (U i).normalCore).index ≠ 12 := by
  intro h
  have hd := (twelve_eleven W.sev h).trans (index_dvd_of_le (normal_le_normalCore.mpr
    (le_sup_right : (U i).normalCore ≤ U j ⊔ (U i).normalCore)))
  have he := W.smooth ((U i).normalCore.index_dvd_card.trans W.hd) 11 (by decide) hd
  simp at he
  exact hi (he ▸ hd)

omit [Fintype ι] in
theorem proj_nine (W : Inside n p U g) {i : ι} (hi : (U i).index = 30)
    (j : ι) : (U j ⊔ (U i).normalCore).index ≠ 9 := by
  intro h
  have hn : i ≠ j := by
    rintro rfl
    rw [sup_of_le_left (U i).normalCore_le,hi] at h
    contradiction
  have := nine_partner h (nine_active W.sev h) (project_disjoint (W.part.disjoint hn)).symm
  omega

theorem mixed (W : Inside n p U g) {i : ι} (hi : ¬p ∣ (U i).normalCore.index)
    (hm : ∀ j, 21 ≤ (U j).index) (ho : ∀ j, (U j).index ≠ 24) : InnerPrice n U := by
  have h (j : ι) : ∃ d, d ∣ (U j).index ∧ 8 ≤ d ∧ ¬p ∣ d ∧ d ∉ ([12] : List ℕ) :=
    ⟨(U j ⊔ (U i).normalCore).index,index_dvd_of_le le_sup_left,W.proj_min j,
      fun he => hi (he.trans (index_dvd_of_le le_sup_right)),by simp [W.proj_twelve hi]⟩
  have hc : Coarse p [12] [24] U := ⟨hm,by simpa using ho,h⟩
  have hp := W.mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · by_cases ht : ∀ j, (U j).index ≠ 30
    · exact Cover.bound W ⟨hm,fun j => by simp [ho j,ht j],h⟩ _ coarse11Check
    push Not at ht
    obtain ⟨k,hk⟩ := ht
    by_cases ha : 11 ∣ (U k).normalCore.index
    · exact W.one_active (by omega) ha
    refine Cover.bound W ⟨hm,by simpa using ho,?_⟩ _ coarse11bCheck
    intro j
    exact ⟨(U j ⊔ (U k).normalCore).index,index_dvd_of_le le_sup_left,W.proj_min j,
      fun he => ha (he.trans (index_dvd_of_le le_sup_right)),by simp [W.proj_twelve ha,W.proj_nine hk]⟩
  · exact Cover.bound W hc _ coarse13Check
  · exact Cover.bound W hc _ coarse17Check
  · exact Cover.bound W hc _ coarse19Check
  exact Cover.bound W hc _ coarse23Check

end HerzogSchonheim.Exponents.Inside
