module

public import HerzogSchonheim.BandRest
public import HerzogSchonheim.BigFamily
public import HerzogSchonheim.LastCharge

/-! # All pairwise intersecting prime supports in the presence of the fifth prime -/

public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n p : ℕ}

set_option maxHeartbeats 30000000

variable (W : Family n p H g)
include W

omit [Fintype ι] in
private theorem choose (q : ℕ) :
    (∀ i, ¬p ∣ (H i).index → ¬7 ∣ (H i).index → q ∣ (H i).index) ∨
    (∀ j, (q ≠ 2 ∧ 2 ∣ (H j).index) ∨ (q ≠ 3 ∧ 3 ∣ (H j).index) ∨ (q ≠ 5 ∧ 5 ∣ (H j).index)) := by
  by_cases h : ∀ i, ¬p ∣ (H i).index → ¬7 ∣ (H i).index → q ∣ (H i).index
  · exact .inl h
  push Not at h
  obtain ⟨i,hpi0,hi,hq⟩ := h
  right
  intro j
  obtain ⟨r,hp,hj,hpi⟩ := W.shared (j := j) (k := i)
  have he : q ≠ r := fun e => hq (e.symm ▸ hpi)
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> tauto

theorem tail (hN : ∀ V : Subgroup G, V.index = 7 → ¬V.Normal)
    (hm : ∀ i, 15 ≤ (H i).index) (h18 : ∀ i, (H i).index ≠ 18)
    (hsmall : (∀ i, 7 ∣ (H i).normalCore.index) → ∀ i, (H i).index ≠ 16 ∧ (H i).index ≠ 20)
    (hn : (∀ i, (H i).index ≠ 15) ∨ ∃ i, (H i).index < 29 ∧ ¬7 ∣ (H i).normalCore.index) :
    Price29 n H := by
  by_cases hall : ∀ j, ¬p ∣ (H j).index → 7 ∣ (H j).index
  · exact W.only_seven (fun i => by have := hm i;omega) hall
  push Not at hall
  obtain ⟨u,hpu,h7u⟩ := hall
  by_cases large : ∀ i, 58 ≤ (H i).index
  · exact W.big large hpu h7u
  push Not at large
  obtain ⟨k,hk⟩ := large
  by_cases hk' : p ∣ (H k).normalCore.index
  · exact W.active_short hk hk'
  have he := W.extra hk'
  by_cases h2 : ∀ i, 2 ∣ (H i).index
  · exact W.even hN hm hk' h2 h18 hsmall
  by_cases h3 : ∀ i, 3 ∣ (H i).index
  · exact W.three hm he h3 h18 hn
  by_cases h5 : ∀ i, 5 ∣ (H i).index
  · refine W.charged five_charge ?_ ?_
    swap
    · intro i _ t ht
      exact ⟨5,by simp,by have := h5 i;omega⟩
    exact (W.minimum (A := [15,20,25,35]) (R := [5]) (by decide +kernel) hm
      (fun i => ⟨5,by simp,h5 i⟩)).trans (by decide +kernel)
  have hr (i : ι) (hp : ¬p ∣ (H i).index) (hi : ¬7 ∣ (H i).index) :
      6 ∣ (H i).index ∨ 10 ∣ (H i).index ∨ 15 ∣ (H i).index := by
    have := W.multiple 2 h2 hp
    have := W.multiple 3 h3 hp
    have := W.multiple 5 h5 hp
    omega
  have hs := W.mark_support hpu h7u
  have easy {R S L : List ℕ} {c : ℚ} (ht : GoodRow R S [] L c)
      (hu : OverlapCheck L [7,8,9,10,12,15,25]) (hc : upper L [7,8,9,10,12,15,25] ≤ 1237/10000)
      (hR : ∀ i, ¬p ∣ (H i).index → ¬7 ∣ (H i).index → ByList R (H i).index)
      (hS : ∀ i t, (H i).index = 7*t → ByList S t) : Price29 n H := by
    refine W.all_fee ((W.band ht hu he hm (by simp) ⟨hR,fun i _ => hS i⟩).trans hc) ?_
    intro i _ t ht
    have := hs i
    simp [ByList,or_and_right,exists_or]
    omega
  rcases W.choose 5 with a | a <;> rcases W.choose 3 with b | b <;> rcases W.choose 2 with c | c
  · apply easy TailRow.thirty (by decide +kernel) (by decide +kernel)
    · intro i hp hi;exact ⟨30,by simp,by have := a i hp hi;have := b i hp hi;have := c i hp hi;omega⟩
    intro i t he
    have := hs i
    simp [ByList,or_and_right,exists_or]
    omega
  · refine W.last_fifteen ?_ ?_
    · exact (W.band TailRow.fifteen (by decide +kernel) he hm (by simp)
        ⟨fun i hp hi => ⟨15,by simp,by have := a i hp hi;have := b i hp hi;omega⟩,
        fun i _ t ht => by have := c i;simp [ByList,or_and_right,exists_or];omega⟩).trans
          (by decide +kernel)
    intro i _ t he
    have := c i
    simp [ByList,or_and_right,exists_or]
    omega
  · have hh (i : ι) (t : ℕ) (he : (H i).index = 7*t) : ByList [2,5] t := by
      have := b i
      simp [ByList,or_and_right,exists_or]
      omega
    refine W.charged lastTen_charge ?_ (fun i _ => hh i)
    refine (W.band TailRow.ten (by decide +kernel) he hm (by simp) ⟨?_,?_⟩).trans (by decide +kernel)
    · intro i hp hi;exact ⟨10,by simp,by have := a i hp hi;have := c i hp hi;omega⟩
    intro i _ t he
    have := b i
    simp [ByList,or_and_right,exists_or]
    omega
  · have hh (i : ι) (t : ℕ) (ht : (H i).index = 7*t) : ByList [5,6] t := by
      have := b i
      have := c i
      simp [ByList,or_and_right,exists_or]
      omega
    refine W.charged lastPair_charge ?_ (fun i _ => hh i)
    refine (W.band TailRow.tenPair (by decide +kernel) he hm (by simp) ⟨?_,fun i _ => hh i⟩).trans
      (by decide +kernel)
    · intro i hp hi
      have := a i hp hi
      have := hr i hp hi
      simp [ByList,or_and_right,exists_or]
      omega
  · apply W.single hm he h18 hsmall
    · intro i hp hi;exact ⟨6,by simp,by have := b i hp hi;have := c i hp hi;omega⟩
    intro i t he
    have := a i
    simp [ByList,or_and_right,exists_or]
    omega
  · apply W.double_tail hm he h18 hn hsmall
    · intro i hp hi
      have := b i hp hi
      have := hr i hp hi
      simp [ByList,or_and_right,exists_or]
      omega
    intro i t he
    have := a i
    have := c i
    simp [ByList,or_and_right,exists_or]
    omega
  · apply W.mixed hN hm he h18 hsmall
    · intro i hp hi
      have := c i hp hi
      have := hr i hp hi
      simp [ByList,or_and_right,exists_or]
      omega
    intro i t he
    have := a i
    have := b i
    simp [ByList,or_and_right,exists_or]
    omega
  apply W.triple_tail hm he h18 hn
  · intro i hp hi
    simpa [ByList,or_and_right,exists_or] using hr i hp hi
  intro i t he
  have := a i
  have := b i
  have := c i
  simp [ByList,or_and_right,exists_or]
  omega


end HerzogSchonheim.Exponents.Family
