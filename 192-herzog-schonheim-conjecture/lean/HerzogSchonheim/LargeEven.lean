module

public import HerzogSchonheim.Omissions
public import HerzogSchonheim.TailEven
public import HerzogSchonheim.TailMixed
public import HerzogSchonheim.ChargedRows

/-! # The cases with even indices away from seven -/

public section
namespace HerzogSchonheim.Exponents.SevenData
open Finset
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} (W : SevenData n H g)
include W

theorem even_tail (hm : ∀ i, 15 ≤ (H i).index) (h2 : ∀ i, 2 ∣ (H i).index) :
    MarkPrice n H := by
  have hr (i : ι) (_ : ¬7 ∣ (H i).index) : ByList [2] (H i).index := ⟨2,by simp,h2 i⟩
  have hs (i : ι) (t : ℕ) (h : (H i).index = 7*t) : ByList [2] t := by
    have := h2 i
    exact ⟨2,by simp,by omega⟩
  by_cases ha : ∀ i, 7 ∣ (H i).normalCore.index
  · refine W.affordable (b := 14) (by decide)
      (fun i h => (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd (h2 i) h.dvd) ?_
    rcases W.exclusions ha with ho | ho | ho
    · exact (add_le_add_left (W.row_price TailRow.evenA hm ho hr hs) _).trans (by decide +kernel)
    · exact (add_le_add_left (W.row_price TailRow.evenB hm ho hr hs) _).trans (by decide +kernel)
    exact (add_le_add_left (W.row_price TailRow.evenC hm ho hr hs) _).trans (by decide +kernel)
  refine W.charged TailRow.evenSmall even_charge (by decide) hm hr ?_
  intro i t ht
  have := h2 i
  obtain ⟨a,ha,hh⟩ := W.smooth_seven ha i t ht
  simp only [ByList,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
  simp [highList] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem mixed_tail (hm : ∀ i, 15 ≤ (H i).index)
    (hr : ∀ i, ¬7 ∣ (H i).index → ByList [6,10] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [2,15] t) : MarkPrice n H := by
  refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
  by_cases ha : ∀ i, 7 ∣ (H i).normalCore.index
  · rcases W.exclusions ha with ho | ho | ho
    · have h := W.row_price TailRow.mixedA hm (fun i h => ho i (by simp at h; simp [h])) hr hs
      exact (add_le_add_left h _).trans (by decide +kernel)
    · have h := W.row_price TailRow.mixedB hm (fun i h => ho i (by simp at h ⊢;tauto)) hr hs
      exact (add_le_add_left h _).trans (by decide +kernel)
    have h := W.row_price TailRow.mixedA hm (fun i h => ho i (by simp at h; simp [h])) hr hs
    exact (add_le_add_left h _).trans (by decide +kernel)
  have he (i : ι) (t : ℕ) (ht : (H i).index = 7*t) : ByList [8,10,12,15,18,25] t := by
    obtain ⟨a,ha',hh⟩ := W.smooth_seven ha i t ht
    have hu := hs i t ht
    simp only [ByList,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left] at hu ⊢
    simp [highList] at ha'
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact (add_le_add_left (W.row_price TailRow.mixedSmall hm (by simp) hr he) _).trans (by decide +kernel)

end HerzogSchonheim.Exponents.SevenData
