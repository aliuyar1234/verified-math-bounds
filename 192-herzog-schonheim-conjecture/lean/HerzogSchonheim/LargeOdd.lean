module

public import HerzogSchonheim.LargeEven
public import HerzogSchonheim.TailOdd

/-! # Intersecting prime supports on the remaining rows -/

public section
namespace HerzogSchonheim.Exponents.SevenData
open Finset
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} (W : SevenData n H g)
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

set_option maxHeartbeats 2000000 in
theorem large (hm : ∀ i, 15 ≤ (H i).index) : MarkPrice n H := by
  by_cases h2 : ∀ i, 2 ∣ (H i).index
  · exact W.even_tail hm h2
  by_cases h3 : ∀ i, 3 ∣ (H i).index
  · refine W.affordable (b := 21) (by decide)
      (fun i h => (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd (h3 i) h.dvd) ?_
    have h := W.row_price TailRow.three hm (by simp) (fun i _ => ⟨3,by simp,h3 i⟩)
      (fun i _ he => ⟨3,by simp,by have := h3 i;omega⟩)
    exact (add_le_add_left h _).trans (by decide +kernel)
  by_cases h5 : ∀ i, 5 ∣ (H i).index
  · refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
    have h := W.row_price TailRow.five hm (by simp) (fun i _ => ⟨5,by simp,h5 i⟩)
      (fun i _ he => ⟨5,by simp,by have := h5 i;omega⟩)
    exact (add_le_add_left h _).trans (by decide +kernel)
  by_cases h7 : ∀ i, 7 ∣ (H i).index
  · exact W.all_seven h7
  have hr (i : ι) (hi : ¬7 ∣ (H i).index) :
      6 ∣ (H i).index ∨ 10 ∣ (H i).index ∨ 15 ∣ (H i).index := by
    have hu := W.multiple 2 h2 i
    have hv := W.multiple 3 h3 i
    have hw := W.multiple 5 h5 i
    omega
  have hs (i : ι) : 2 ∣ (H i).index ∨ 3 ∣ (H i).index ∨ 5 ∣ (H i).index := by
    have := W.multiple 7 h7 i
    omega
  have easy {R S L : List ℕ} {c : ℚ} (ht : GoodRow R S [] L c) (hc : c + 18/125 / 7 ≤ 6/35)
      (hR : ∀ i, ¬7 ∣ (H i).index → ByList R (H i).index)
      (hS : ∀ i t, (H i).index = 7*t → ByList S t) : MarkPrice n H :=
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
  · apply W.charged TailRow.single single_charge (by decide +kernel) hm
    · intro i hi;exact ⟨6,by simp,by have := b i hi;have := c i hi;omega⟩
    intro i t he
    have := a i
    simp [ByList,or_and_right,exists_or]
    omega
  · apply W.charged TailRow.double double_charge (by decide +kernel) hm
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
  · apply W.mixed_tail hm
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
  apply W.charged TailRow.triple triple_charge (by decide +kernel) hm
  · intro i hi
    simpa [ByList,or_and_right,exists_or] using hr i hi
  intro i t he
  have := a i
  have := b i
  have := c i
  simp [ByList,or_and_right,exists_or]
  omega

end HerzogSchonheim.Exponents.SevenData
