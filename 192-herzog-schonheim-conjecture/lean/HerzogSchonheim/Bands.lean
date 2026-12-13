module

public import HerzogSchonheim.FamilyPairs
public import HerzogSchonheim.PackTables

/-! # Projecting a large-prime multiple to a small action -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n p : ℕ}

namespace Family

def Extra (p : ℕ) (H : ι → Subgroup G) (B : List ℕ) : Prop :=
  ∀ j, p ∣ (H j).index → ByList B (H j).index

def Restrict (p : ℕ) (H : ι → Subgroup G) (R S : List ℕ) : Prop :=
  (∀ i, ¬p ∣ (H i).index → ¬7 ∣ (H i).index → ByList R (H i).index) ∧
  ∀ i, ¬p ∣ (H i).index → ∀ t, (H i).index = 7*t → ByList S t

variable (W : Family n p H g)
include W

omit [Finite G] in
theorem band {R S miss L B : List ℕ} {c : ℚ} (ht : GoodRow R S miss L c)
    (hu : OverlapCheck L B) (hb : Extra p H B)
    (hm : ∀ i, 15 ≤ (H i).index) (ho : ∀ i, (H i).index ∉ miss)
    (h : Restrict p H R S) : density (theta n) (indices H univ) id ≤ upper L B := by
  refine W.toFifth.computed hu ?_
  intro d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  by_cases hp : p ∣ (H i).index
  · obtain ⟨b,hb,hbd⟩ := hb i hp
    exact .inr ⟨b,hb,W.toFifth.move_divisor (hu.2.2.1 b hb) (W.order i) hp hbd⟩
  left
  obtain ⟨_,_,_,hr,hs⟩ := ht
  have hf := W.toFifth.smooth (W.order i) hp
  by_cases hh : 7 ∣ (H i).index
  · obtain ⟨t,he⟩ := hh
    obtain ⟨a,ha,h⟩ := h.2 i hp t he
    exact branch_sound (Nat.mul_pos (by decide) (hs a ha).1) (hs a ha).2 hf (hm i)
      (ho i) (W.posi _) (by rw [he];exact mul_dvd_mul_left 7 h)
  obtain ⟨a,ha,h⟩ := h.1 i hp hh
  refine branch_sound (hr a ha).1 (hr a ha).2 ?_ (hm i) (ho i) (W.posi _) h
  intro q hq hd
  have hq7 : q ≠ 7 := fun e => hh (e ▸ hd)
  simpa [hq7] using hf _ hq hd

omit [Fintype ι] in
theorem small_core {i : ι} (hi : (H i).index < 29) : ¬p ∣ (H i).normalCore.index :=
  fun h => hi.not_ge (W.large.trans (W.prime.dvd_factorial.mp
    (h.trans (H i).index_normalCore_dvd_factorial_index)))

omit [Fintype ι] in
theorem project {i j : ι} (hi : ¬p ∣ (H i).normalCore.index) (hij : i ≠ j) :
    let V := H j ⊔ (H i).normalCore
    7 ≤ V.index ∧ V.index ≠ 12 ∧ ¬p ∣ V.index ∧ V.index ∣ (H j).index := by
  let V := H j ⊔ (H i).normalCore
  have hd := project_disjoint (W.part.disjoint hij)
  have hn : V ≠ ⊤ := by
    intro he
    exact Set.disjoint_left.mp hd (mem_own H g i)
      (by change g i ∈ g j • (V : Set G);rw [he,mem_leftCoset_iff];trivial)
  have hh : V.index ∣ (H i).normalCore.index := index_dvd_of_le le_sup_right
  exact ⟨W.min _ hn,W.no_twelve,fun h => hi (h.trans hh),
    index_dvd_of_le le_sup_left⟩

omit W [Finite G] [Fintype ι] in
theorem different {i j : ι} (hi : ¬p ∣ (H i).normalCore.index) (hj : p ∣ (H j).index) : i ≠ j := by
  intro e
  subst j
  exact hi (hj.trans (index_dvd_of_le (H i).normalCore_le))

omit [Fintype ι] in
theorem extra {i : ι} (hi : ¬p ∣ (H i).normalCore.index) : Extra p H [7,8,9,10,12,15,25] := by
  intro j hj
  let V := H j ⊔ (H i).normalCore
  obtain ⟨hl,_,hp,hd⟩ := W.project hi (different hi hj)
  by_cases h : 7 ∣ V.index
  · exact ⟨7,by simp,h.trans hd⟩
  have hs : Smooth235 V.index := by
    intro q hq hqd
    have hu := W.toFifth.smooth (hd.trans (W.order j)) hp q hq hqd
    have hq7 : q ≠ 7 := fun e => h (e ▸ hqd)
    simpa [hq7] using hu
  obtain ⟨a,ha,hh⟩ := hs.high (by change 7 ≤ V.index at hl;omega)
  exact ⟨a,List.mem_cons_of_mem _ ha,hh.trans hd⟩

omit [Fintype ι] in
theorem even_extra {i : ι} (hi : ¬p ∣ (H i).normalCore.index) (he : ∀ j, 2 ∣ (H j).index) :
    Extra p H [8,10,14,18] := by
  intro j hj
  let V := H j ⊔ (H i).normalCore
  obtain ⟨hl,h12,hp,hd⟩ := W.project hi (different hi hj)
  have h2 := he j
  by_cases h : 7 ∣ V.index
  · have := h.trans hd
    exact ⟨14,by simp,by omega⟩
  have hs : Smooth235 V.index := by
    intro q hq hqd
    have hu := W.toFifth.smooth (hd.trans (W.order j)) hp q hq hqd
    have hq7 : q ≠ 7 := fun e => h (e ▸ hqd)
    simpa [hq7] using hu
  obtain ⟨a,ha,hh⟩ := hs.high (by change 7 ≤ V.index at hl;omega)
  have hd' := hh.trans hd
  have ht : 12 ∣ V.index → 8 ∣ (H j).index ∨ 10 ∣ (H j).index ∨ 18 ∣ (H j).index := by
    rintro ⟨t,ht⟩
    obtain ⟨q,hq,hqt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by
      intro e;rw [e,mul_one] at ht;exact h12 ht)
    have hq' : 12*q ∣ V.index := by rw [ht];exact mul_dvd_mul_left _ hqt
    have hqj := hq'.trans hd
    rcases hs _ hq ((dvd_mul_left _ _).trans hq') with rfl | rfl | rfl <;> omega
  simp [highList] at ha
  simp [ByList,or_and_right,exists_or]
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end Family
end HerzogSchonheim.Exponents
