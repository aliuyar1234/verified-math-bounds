module

public import HerzogSchonheim.PackEven
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # All pairwise intersecting prime supports among the large indices -/

public section
namespace HerzogSchonheim.Exponents.Pack
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} {β : ℚ} (W : Pack n H g β)
include W

omit [Fintype ι] in
private theorem choose (q : ℕ) :
    (∀ i, ¬7 ∣ (H i).index → q ∣ (H i).index) ∨
    (∀ j, (q ≠ 2 ∧ 2 ∣ (H j).index) ∨ (q ≠ 3 ∧ 3 ∣ (H j).index) ∨ (q ≠ 5 ∧ 5 ∣ (H j).index)) := by
  by_cases h : ∀ i, ¬7 ∣ (H i).index → q ∣ (H i).index
  · exact .inl h
  push Not at h
  obtain ⟨i,hi,hq⟩ := h
  right
  intro j
  obtain ⟨p,hp,hj,hpi⟩ := W.shared (j := j) (k := i)
  have he : q ≠ p := fun e => hq (e.symm ▸ hpi)
  rcases hp with rfl | rfl | rfl | rfl <;> tauto

omit [Fintype ι] in
private theorem multiple (q : ℕ) (h : ¬∀ i, q ∣ (H i).index) (j : ι) :
    (q ≠ 2 ∧ 2 ∣ (H j).index) ∨ (q ≠ 3 ∧ 3 ∣ (H j).index) ∨
    (q ≠ 5 ∧ 5 ∣ (H j).index) ∨ (q ≠ 7 ∧ 7 ∣ (H j).index) := by
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨p,hp,hj,hpi⟩ := W.shared (j := j) (k := i)
  have he : q ≠ p := fun e => hi (e.symm ▸ hpi)
  rcases hp with rfl | rfl | rfl | rfl <;> tauto

private theorem fifteen_active {i : ι} (hi : (H i).index = 15) (ha : 7 ∣ (H i).normalCore.index) :
    Margin n H β := by
  refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
  have hh := W.direct [15,21,35] (by decide +kernel) (by decide) (by
    intro j
    by_cases h : i = j
    · exact ⟨15,by simp,by rw [← h,hi]⟩
    simpa [or_and_right,exists_or] using fifteen_partner W.min hi ha (W.disjoint h))
  exact (add_le_add_left hh _).trans (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem large (hm : ∀ i, 15 ≤ (H i).index) : Margin n H β := by
  by_cases h15 : ∃ i, (H i).index = 15 ∧ 7 ∣ (H i).normalCore.index
  · obtain ⟨i,hi,ha⟩ := h15
    exact W.fifteen_active hi ha
  have hlow (ha : ∀ i, 7 ∣ (H i).normalCore.index) (i : ι) : (H i).index ≠ 15 :=
    fun h => h15 ⟨i,h,ha i⟩
  have hn : (∀ i, (H i).index ≠ 15) ∨ (∀ i, (H i).index ≠ 21 ∧ (H i).index ≠ 42) := by
    by_cases h : ∀ i, 7 ∣ (H i).normalCore.index
    · exact .inl (hlow h)
    right
    intro i
    exact ⟨fun e => (by decide : ¬ByList [9,10,12,15,16,25] 3) (W.smooth_seven h i 3 e),
      fun e => (by decide : ¬ByList [9,10,12,15,16,25] 6) (W.smooth_seven h i 6 e)⟩
  by_cases h16 : ∃ i, (H i).index = 16 ∧ 7 ∣ (H i).normalCore.index
  · obtain ⟨i,hi,ha⟩ := h16
    have hh : ∀ j, 7 ∣ (H j).normalCore.index := fun j => by
      by_cases h : i = j
      · exact h ▸ ha
      exact active_both W.min ha (by omega) (W.disjoint h)
    exact W.sixteen hm hi ha (hlow hh)
  have no16 (ha : ∀ i, 7 ∣ (H i).normalCore.index) (i : ι) : (H i).index ≠ 16 :=
    fun h => h16 ⟨i,h,ha i⟩
  by_cases h18 : ∃ i, (H i).index = 18
  · obtain ⟨i,hi⟩ := h18
    have ha := W.active_eighteen hi
    have hh : ∀ j, 7 ∣ (H j).normalCore.index := fun j => by
      by_cases h : i = j
      · exact h ▸ ha
      exact active_both W.min ha (by omega) (W.disjoint h)
    exact W.eighteen hm hi (hlow hh) (no16 hh)
  push Not at h18
  by_cases h20 : ∃ i, (H i).index = 20 ∧ 7 ∣ (H i).normalCore.index
  · obtain ⟨i,hi,ha⟩ := h20
    have hh : ∀ j, 7 ∣ (H j).normalCore.index := fun j => by
      by_cases h : i = j
      · exact h ▸ ha
      exact active_both W.min ha (by omega) (W.disjoint h)
    exact W.twenty hm hi ha (fun i => by simp [hlow hh i,no16 hh i,h18 i])
  by_cases h2 : ∀ i, 2 ∣ (H i).index
  · exact W.even_tail hm h2 h18 (fun h i => ⟨no16 h i,fun e => h20 ⟨i,e,h i⟩⟩)
  by_cases h3 : ∀ i, 3 ∣ (H i).index
  · have hr (i : ι) (_ : ¬7 ∣ (H i).index) : ByList [3] (H i).index := ⟨3,by simp,h3 i⟩
    have hs (i : ι) (t : ℕ) (he : (H i).index = 7*t) : ByList [3] t :=
      ⟨3,by simp,by have := h3 i;omega⟩
    refine W.affordable (b := 21) (by decide)
      (fun i h => (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd (h3 i) h.dvd) ?_
    rcases hn with h | h
    · have hh := W.row_price TailRow.threeA hm (fun j => by simp [h j]) hr hs
      exact (add_le_add_left hh _).trans (by decide +kernel)
    have hh := W.row_price TailRow.threeB hm (fun j => by simp [(h j).1]) hr hs
    exact (add_le_add_left hh _).trans (by decide +kernel)
  by_cases h5 : ∀ i, 5 ∣ (H i).index
  · refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
    have h := W.row_price TailRow.five hm (by simp) (fun i _ => ⟨5,by simp,h5 i⟩)
      (fun i _ he => ⟨5,by simp,by have := h5 i;omega⟩)
    exact (add_le_add_left h _).trans (by decide +kernel)
  by_cases h7 : ∀ i, 7 ∣ (H i).index
  · exact W.all_seven h7 (fun i => by have := hm i;omega)
  have hr (i : ι) (hi : ¬7 ∣ (H i).index) :
      6 ∣ (H i).index ∨ 10 ∣ (H i).index ∨ 15 ∣ (H i).index := by
    have hu := W.multiple 2 h2 i
    have hv := W.multiple 3 h3 i
    have hw := W.multiple 5 h5 i
    omega
  have hs (i : ι) : 2 ∣ (H i).index ∨ 3 ∣ (H i).index ∨ 5 ∣ (H i).index := by
    have := W.multiple 7 h7 i
    omega
  have easy {R S L : List ℕ} {c : ℚ} (ht : GoodRow R S [] L c) (hc : c + 202/1000 / 7 ≤ 819/5000)
      (hR : ∀ i, ¬7 ∣ (H i).index → ByList R (H i).index)
      (hS : ∀ i t, (H i).index = 7*t → ByList S t) : Margin n H β :=
    W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd)
      ((add_le_add_left (W.row_price ht hm (by simp) hR hS) _).trans (by simpa using hc))
  rcases W.choose 5 with a | a <;> rcases W.choose 3 with b | b <;> rcases W.choose 2 with c | c
  · apply easy TailRow.thirty (by decide +kernel)
    · intro i hi;exact ⟨30,by simp,by have := a i hi;have := b i hi;have := c i hi;omega⟩
    intro i t he
    have := hs i
    simp [ByList,or_and_right,exists_or]
    omega
  · apply easy TailRow.fifteen (by decide +kernel)
    · intro i hi;exact ⟨15,by simp,by have := a i hi;have := b i hi;omega⟩
    intro i t he
    have := c i
    simp [ByList,or_and_right,exists_or]
    omega
  · apply easy TailRow.ten (by decide +kernel)
    · intro i hi;exact ⟨10,by simp,by have := a i hi;have := c i hi;omega⟩
    intro i t he
    have := b i
    simp [ByList,or_and_right,exists_or]
    omega
  · apply easy TailRow.tenPair (by decide +kernel)
    · intro i hi
      have := a i hi
      have := hr i hi
      simp [ByList,or_and_right,exists_or]
      omega
    intro i t he
    have := b i
    have := c i
    simp [ByList,or_and_right,exists_or]
    omega
  · apply W.single_tail hm h18
    · intro i hi;exact ⟨6,by simp,by have := b i hi;have := c i hi;omega⟩
    intro i t he
    have := a i
    simp [ByList,or_and_right,exists_or]
    omega
  · apply W.double_tail hm h18 (hn.imp_right (fun h i => (h i).1))
    · intro i hi
      have := b i hi
      have := hr i hi
      simp [ByList,or_and_right,exists_or]
      omega
    intro i t he
    have := a i
    have := c i
    simp [ByList,or_and_right,exists_or]
    omega
  · apply W.mixed_tail hm h18
    · intro i hi
      have := c i hi
      have := hr i hi
      simp [ByList,or_and_right,exists_or]
      omega
    intro i t he
    have := a i
    have := b i
    simp [ByList,or_and_right,exists_or]
    omega
  apply W.triple_tail hm h18 (hn.imp_right (fun h i => (h i).2))
  · intro i hi
    simpa [ByList,or_and_right,exists_or] using hr i hi
  intro i t he
  have := a i
  have := b i
  have := c i
  simp [ByList,or_and_right,exists_or]
  omega

end HerzogSchonheim.Exponents.Pack
