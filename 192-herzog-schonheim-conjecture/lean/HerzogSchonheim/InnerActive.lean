module

public import HerzogSchonheim.ThirteenBlock
public import HerzogSchonheim.After11
public import HerzogSchonheim.After13
public import HerzogSchonheim.After17
public import HerzogSchonheim.After19
public import HerzogSchonheim.After23
public import HerzogSchonheim.Index27
public import HerzogSchonheim.Index28
public import HerzogSchonheim.Index30

/-! # The inner estimate whenever the fifth prime acts in every small image -/

public section
namespace HerzogSchonheim.Exponents.Inside
open Finset Subgroup Table
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ}

theorem thirteen_large (W : Inside n 13 U g) (hm : ∀ i, 27 ≤ (U i).index)
    (ha : ∀ i, (U i).index < 104 → 13 ∣ (U i).normalCore.index) : InnerPrice n U := by
  have he (i : ι) : (U i).index ≠ 36 := by
    intro hi
    have := W.toLast.thirteen.applies W.prime W.hd (U i) (ha _ (by omega))
    unfold thirteenSet at this
    omega
  have hpair (i j : ι) (hi : (U i).index = 28 ∨ (U i).index = 30)
      (hj : (U j).index = 30 ∨ (U j).index = 32 ∨ (U j).index = 40)
      (hne : (U i).index ≠ (U j).index) : False :=
    thirteen_pair W.min hi hj hne (ha _ (by omega)) (W.part.disjoint (fun h => hne (h ▸ rfl)))
  by_cases h : ∃ i, (U i).index = 27
  · obtain ⟨i,hi⟩ := h
    apply Plan.sound W _ index27Check
    intro j
    have ht : reach index27R [] [13,2,3,5,7] 27 9 3 = true := by decide +kernel
    refine reach_sound (by decide : 0 < 3) ht (W.smooth ((U j).index_dvd_card.trans W.hd))
      (hm j) (by simp) ?_
    obtain ⟨q,hq,hq',hu,hv⟩ := W.shared (j := j) (k := i)
    rw [hi] at hv
    have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
      (hq.dvd_of_dvd_pow (n := 3) hv)
    exact hq3 ▸ hu
  push Not at h
  by_cases h28 : ∃ i, (U i).index = 28
  · obtain ⟨i,hi⟩ := h28
    apply index28 W (fun j => by have := hm j;have := h j;omega)
    intro j hj
    simp at hj
    have := he j
    exact hpair i j (.inl hi) (by omega) (by omega)
  push Not at h28
  have h30 (j : ι) : 30 ≤ (U j).index ∧ (U j).index ≠ 31 := by
    have h29 : (U j).index ≠ 29 := fun e => (by decide : 29 ∉ [13,2,3,5,7])
      (W.smooth ((U j).index_dvd_card.trans W.hd) _ (by decide) (by rw [e]))
    have h31 : (U j).index ≠ 31 := fun e => (by decide : 31 ∉ [13,2,3,5,7])
      (W.smooth ((U j).index_dvd_card.trans W.hd) _ (by decide) (by rw [e]))
    have := hm j
    have := h j
    have := h28 j
    omega
  by_cases h' : ∃ i, (U i).index = 30
  · obtain ⟨i,hi⟩ := h'
    apply index30 W (fun j => (h30 j).1)
    intro j hj
    simp at hj
    have := he j
    exact hpair i j (.inr hi) (by omega) (by omega)
  push Not at h'
  exact after13 W (fun i => by have := h30 i;have := h' i;omega) (fun i => by simp [he i])

theorem active (W : Inside n p U g)
    (ha : ∀ i, (U i).index < 8*p → p ∣ (U i).normalCore.index) : InnerPrice n U := by
  have hp := W.prime.pos
  by_cases h : ∀ i, 2*p ≤ (U i).index
  swap
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact W.near (ha i (by omega)) hi
  by_cases he : ∃ i, (U i).index = 2*p
  · obtain ⟨i,hi⟩ := he
    exact W.double hi h
  push Not at he
  have hm (i : ι) : 2*p+1 ≤ (U i).index := by have := h i;have := he i;omega
  have hh := W.mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl
  · apply after11 W hm
    intro i hi
    simp at hi
    have := W.toLast.eleven.applies W.prime W.hd (U i) (ha _ (by omega))
    unfold elevenSet at this
    omega
  · exact thirteen_large W hm ha
  · exact after17 W hm (by simp)
  · exact after19 W hm (by simp)
  exact after23 W hm (by simp)

theorem one_active (W : Inside n p U g) {i : ι} (hi : (U i).index < 8*p)
    (ha : p ∣ (U i).normalCore.index) : InnerPrice n U :=
  W.active (fun j _ => W.active_small hi ha j)

end HerzogSchonheim.Exponents.Inside
