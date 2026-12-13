module

public import HerzogSchonheim.PackBlocks
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Restrictions on the divisors left after removing a factor of seven -/

public section
namespace HerzogSchonheim.Exponents.Pack
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} {β : ℚ} (W : Pack n H g β)
include W

omit [Finite G] [Fintype ι] in
theorem factors {i : ι} : ∀ q : ℕ, q.Prime → q ∣ (H i).index → q ∈ [2,3,5,7] := by
  intro q hq hd
  simpa using W.primes q hq hd

omit [Finite G] in
theorem row_price {R S miss L : List ℕ} {c : ℚ} (ht : GoodRow R S miss L c)
    (hm : ∀ i, 15 ≤ (H i).index) (ho : ∀ i, (H i).index ∉ miss)
    (hR : ∀ i, ¬7 ∣ (H i).index → ByList R (H i).index)
    (hS : ∀ i t, (H i).index = 7*t → ByList S t) :
    density (theta n) (indices H univ) id ≤ c := by
  obtain ⟨ht,hc,hL,hr,hs⟩ := ht
  refine (W.calc_list L ht hL ?_).trans hc
  intro d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  have hp := hm i
  by_cases hh : 7 ∣ (H i).index
  · obtain ⟨t,he⟩ := hh
    obtain ⟨a,ha,h⟩ := hS i t he
    exact branch_sound (Nat.mul_pos (by decide) (hs a ha).1) (hs a ha).2 W.factors hp
      (ho i) (by omega) (by rw [he];exact mul_dvd_mul_left 7 h)
  obtain ⟨a,ha,h⟩ := hR i hh
  refine branch_sound (hr a ha).1 (hr a ha).2 ?_ hp (ho i) (by omega) h
  intro q hq hd
  have := W.factors q hq hd
  simp at this ⊢
  exact this.imp_right fun h => h.imp_right fun h => h.resolve_right fun he => hh (he ▸ hd)

omit [Fintype ι] in
theorem exclusions (ha : ∀ i, 7 ∣ (H i).normalCore.index) :
    (∀ i, (H i).index ∉ [16,18]) ∨ (∀ i, (H i).index ∉ [16,20,50]) ∨
      (∀ i, (H i).index ∉ [18,20]) := by
  have hh (i j : ι) (h : ((H j).index = 18 ∧ (H i).index = 16) ∨
      ((H j).index = 20 ∧ ((H i).index = 16 ∨ (H i).index = 18))) : False := by
    obtain ⟨C,hC,hi⟩ := W.pair_blocks (B := H j) (by omega) (ha _)
    have he : i ≠ j := by intro e;subst j;omega
    exact no_pair_orbit W.min (by omega) (ha i) (active_pair_blocks hC hi (ha j)) hC hi
      (W.disjoint he)
  by_cases h : ∃ i, (H i).index = 18
  · obtain ⟨i,hi⟩ := h
    right;left
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with hj | hj | hj
    · exact hh j i (.inl ⟨hi,hj⟩)
    · exact hh i j (.inr ⟨hj,.inr hi⟩)
    obtain ⟨C,hC,hc⟩ := W.pair_blocks (.inl hi) (ha _)
    exact eighteen_fifty W.min hi hj (ha i) hC hc (W.disjoint (by intro e;subst j;omega))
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

omit [Fintype ι] in
theorem smooth_seven (ha : ¬∀ i, 7 ∣ (H i).normalCore.index)
    (j : ι) (t : ℕ) (ht : (H j).index = 7*t) : ByList [9,10,12,15,16,25] t := by
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  have hij : i ≠ j := by
    intro e
    subst j
    exact hi ((show 7 ∣ (H i).index from ⟨_,ht⟩).trans (index_dvd_of_le (H i).normalCore_le))
  let B := H j ⊔ (H i).normalCore
  have hd := project_disjoint (W.disjoint hij)
  have hn : B ≠ ⊤ := by
    intro he
    exact Set.disjoint_left.mp hd (mem_own H g i)
      (by change g i ∈ g j • (B : Set G);rw [he,mem_leftCoset_iff];trivial)
  have hk : ¬7 ∣ B.index := fun h => hi (h.trans (index_dvd_of_le le_sup_right))
  have hl : 9 ≤ B.index := by
    have hu : B.index ≠ 8 := fun h => hi ((eight_active W.min h).trans
      (index_dvd_of_le (normal_le_normalCore.mpr le_sup_right)))
    have := W.min _ hn
    omega
  have hu : B.index ∣ (H j).index := index_dvd_of_le le_sup_left
  have hs : Smooth235 B.index := by
    intro q hq hqd
    have := W.primes _ hq (hqd.trans hu)
    exact this.imp_right fun h => h.imp_right fun h => h.resolve_right fun he => hk (he ▸ hqd)
  rw [ht] at hu
  have hbt := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hk).symm.dvd_of_dvd_mul_left hu
  obtain ⟨a,ha,hh⟩ := hs.high (by omega)
  simp [highList] at ha
  have h8 : 8 ∣ B.index → 16 ∣ B.index ∨ 12 ∣ B.index ∨ 10 ∣ B.index := by
    rintro ⟨r,hr⟩
    obtain ⟨q,hq,hqr⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
    have hq' : 8*q ∣ B.index := by rw [hr];exact mul_dvd_mul_left 8 hqr
    rcases hs _ hq ((dvd_mul_left _ _).trans hq') with rfl | rfl | rfl <;> omega
  suffices hh : ByList [9,10,12,15,16,25] B.index by
    obtain ⟨a,ha,hh⟩ := hh
    exact ⟨a,ha,hh.trans hbt⟩
  simp [ByList,or_and_right,exists_or]
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end HerzogSchonheim.Exponents.Pack
