module

public import HerzogSchonheim.PureCount
public import HerzogSchonheim.FifteenPure
public import HerzogSchonheim.SmoothPartner

/-! # The inner estimate in an image involving only two, three and five -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset Subgroup Table
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ}

namespace Inside
variable (W : Inside n p U g)
include W

omit [Finite G] [Fintype ι] in
theorem pure_of_missing {A : Subgroup G} (hp : ¬p ∣ A.normalCore.index)
    (h7 : ¬7 ∣ A.normalCore.index) : Smooth235 A.normalCore.index := by
  intro q hq hd
  have hh := W.smooth (A.normalCore.index_dvd_card.trans W.hd) q hq hd
  have hq1 : q ≠ p := fun e => hp (e ▸ hd)
  have hq2 : q ≠ 7 := fun e => h7 (e ▸ hd)
  simp at hh
  tauto

omit [Fintype ι] in
theorem pure_factor (h : NoPureTen G) {i : ι} (hs : Smooth235 (U i).normalCore.index) (j : ι) :
    let k := (U j ⊔ (U i).normalCore).index
    15 ≤ k ∧ k ≠ 18 ∧ Smooth235 k := by
  let A := U j ⊔ (U i).normalCore
  have hh : Smooth235 A.normalCore.index := fun q hq hd => hs q hq
    (hd.trans (index_dvd_of_le (normal_le_normalCore.mpr le_sup_right)))
  have ht : Smooth235 A.index := fun q hq hd => hh q hq (hd.trans (index_dvd_of_le A.normalCore_le))
  have hl : 8 ≤ A.index := W.proj_min j
  have h7 : ¬7 ∣ A.normalCore.index := fun e => by have := hh 7 (by decide) e;omega
  have h11 : ¬11 ∣ A.normalCore.index := fun e => by have := hh 11 (by decide) e;omega
  have h8 : A.index ≠ 8 := fun e => h7 (eight_active W.sev e)
  have h9 : A.index ≠ 9 := fun e => h7 (nine_active W.sev e)
  have h12 : A.index ≠ 12 := fun e => h11 (twelve_eleven W.sev e)
  have h13 : ¬13 ∣ A.index := fun e => by have := ht 13 (by decide) e;omega
  have hv := h A hh
  have ha := index_dvd_of_le A.normalCore_le
  have hb : ¬7 ∣ A.index := fun e => h7 (e.trans ha)
  have hc : ¬11 ∣ A.index := fun e => h11 (e.trans ha)
  exact ⟨by change 15 ≤ A.index;omega,fun e => eighteen_active W.sev e hh,ht⟩

theorem pure_sixteen (h : NoPureTen G) {i : ι} (hi : (U i).index = 16)
    (hs : Smooth235 (U i).normalCore.index) : InnerPrice n U := by
  apply W.price (L := [16,20,24,30,50]) (by decide +kernel)
  intro j
  by_cases e : i = j
  · subst j
    exact ⟨16,by simp,by rw [hi]⟩
  let B := U j ⊔ (U i).normalCore
  obtain ⟨hl,_,ht⟩ := W.pure_factor h hs j
  have hd := project_disjoint (W.part.disjoint e)
  have he : 2 ∣ B.index := by
    by_contra hn
    apply not_coprime_of_disjoint hd
    rw [hi]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hn).pow_left 4
  have hv : 8 ∣ B.index ∨ 10 ∣ B.index := by
    by_cases h5 : 5 ∣ B.index
    · exact .inr (by omega)
    exact .inl (sixteen_smooth_partner W.sev hi hs hd h5)
  have hh (q : ℕ) (hq : q.Prime) (hd : q ∣ B.index) : q ∈ [2,3,5] := by simpa using ht q hq hd
  have hl16 : 16 ≤ B.index := by change 15 ≤ B.index at hl;omega
  have hr : ByList [16,20,24,30,50] B.index := by
    rcases hv with hv|hv
    · exact reach_sound (L := [16,20,24,30,50]) (miss := []) (m := 16) (k := 3)
        (by decide : 0 < 8) (by decide +kernel) hh hl16 (by simp) hv
    exact reach_sound (L := [16,20,24,30,50]) (miss := []) (m := 16) (k := 3)
      (by decide : 0 < 10) (by decide +kernel) hh hl16 (by simp) hv
  obtain ⟨a,ha,had⟩ := hr
  exact ⟨a,ha,had.trans (index_dvd_of_le le_sup_left)⟩

theorem pure (h : NoPureTen G) {i : ι} (hs : Smooth235 (U i).normalCore.index) :
    InnerPrice n U := by
  have hl (j : ι) : 15 ≤ (U j).index := (W.pure_factor h hs j).1.trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) (index_dvd_of_le le_sup_left))
  by_cases hf : ∃ j, (U j).index = 15
  · obtain ⟨j,hj⟩ := hf
    by_cases hp : p ∣ (U j).normalCore.index
    · exact W.one_active (by have := W.large;omega) hp
    by_cases h7 : 7 ∣ (U j).normalCore.index
    · exact W.fifteen hj h7
    exact W.fifteen_pure h hj (W.pure_of_missing hp h7)
  push Not at hf
  have hm (j : ι) : 16 ≤ (U j).index := by have := hl j;have := hf j;omega
  by_cases he : ∃ j, (U j).index = 16
  · obtain ⟨j,hj⟩ := he
    by_cases hp : p ∣ (U j).normalCore.index
    · exact W.one_active (by have := W.large;omega) hp
    by_cases h7 : 7 ∣ (U j).normalCore.index
    · exact W.sixteen hj h7 hm
    exact W.pure_sixteen h hj (W.pure_of_missing hp h7)
  push Not at he
  have hr (j : ι) : ByList (pureR p) (U j).index := by
    let B := U j ⊔ (U i).normalCore
    have hd : B.index ∣ (U j).index := index_dvd_of_le le_sup_left
    obtain ⟨hl,hn,ht⟩ := W.pure_factor h hs j
    change 15 ≤ B.index at hl
    change B.index ≠ 18 at hn
    have hq (q : ℕ) (hq : q.Prime) (hd : q ∣ B.index) : q ∈ [2,3,5] := by simpa using ht q hq hd
    by_cases h15 : B.index = 15
    · have htest : ∀ q ∈ [11,13,17,19,23], reach (pureR q) [] [q,2,3,5,7] 17 2 15 = true :=
        by decide +kernel
      exact reach_sound (by decide : 0 < 15) (htest _ W.mem)
        (W.smooth ((U j).index_dvd_card.trans W.hd)) (by have := hm j;have := he j;omega)
        (by simp) (h15 ▸ hd)
    by_cases hb : B.index = 16
    · have htest : ∀ q ∈ [11,13,17,19,23], reach (pureR q) [] [q,2,3,5,7] 17 2 16 = true :=
        by decide +kernel
      exact reach_sound (by decide : 0 < 16) (htest _ W.mem)
        (W.smooth ((U j).index_dvd_card.trans W.hd)) (by have := hm j;have := he j;omega)
        (by simp) (hb ▸ hd)
    have htest : ∀ q ∈ [11,13,17,19,23], reach (pureR q) [16,18] [2,3,5] 16 8 1 = true :=
      by decide +kernel
    obtain ⟨a,ha,had⟩ := reach_sound (by decide : 0 < 1) (htest _ W.mem) hq (by omega)
      (by simp [hb,hn]) (one_dvd _)
    exact ⟨a,ha,had.trans hd⟩
  have hp := W.mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact Plan.sound W _ pure11check hr
  · exact Plan.sound W _ pure13check hr
  · exact Plan.sound W _ pure17check hr
  · exact Plan.sound W _ pure19check hr
  exact Plan.sound W _ pure23check hr

end Inside
end HerzogSchonheim.Exponents

