module

public import HerzogSchonheim.PackRow
public import HerzogSchonheim.PackPairs
public import HerzogSchonheim.PackCharge
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Using the action on nine pairs in the remaining tail rows -/

public section
namespace HerzogSchonheim.Exponents.Pack
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} {β : ℚ} (W : Pack n H g β)
include W

theorem even_tail (hm : ∀ i, 15 ≤ (H i).index) (h2 : ∀ i, 2 ∣ (H i).index)
    (h18 : ∀ i, (H i).index ≠ 18)
    (hsmall : (∀ i, 7 ∣ (H i).normalCore.index) → ∀ i, (H i).index ≠ 16 ∧ (H i).index ≠ 20) :
    Margin n H β := by
  have hr (i : ι) (_ : ¬7 ∣ (H i).index) : ByList [2] (H i).index := ⟨2,by simp,h2 i⟩
  have hs (i : ι) (t : ℕ) (h : (H i).index = 7*t) : ByList [2] t := by
    have := h2 i
    exact ⟨2,by simp,by omega⟩
  refine W.affordable (b := 14) (by decide)
    (fun i h => (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd (h2 i) h.dvd) ?_
  by_cases ha : ∀ i, 7 ∣ (H i).normalCore.index
  · have ho (i : ι) : (H i).index ∉ [16,18,20] := by simp [h18 i,(hsmall ha i).1,(hsmall ha i).2]
    exact (add_le_add_left (W.row_price TailRow.twoEven hm ho hr hs) _).trans (by decide +kernel)
  have he (i : ι) (t : ℕ) (ht : (H i).index = 7*t) : ByList [10,12,16,18] t := by
    have := h2 i
    obtain ⟨a,ha,hh⟩ := W.smooth_seven ha i t ht
    simp [ByList,or_and_right,exists_or]
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hu := W.row_price TailRow.evenD hm (fun i => by simp [h18 i]) hr he
  exact (add_le_add_left hu _).trans (by decide +kernel)

omit [Finite G] in
theorem mixed_tail (hm : ∀ i, 15 ≤ (H i).index) (h18 : ∀ i, (H i).index ≠ 18)
    (hr : ∀ i, ¬7 ∣ (H i).index → ByList [6,10] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [2,15] t) : Margin n H β :=
  W.charged mixed_charge (W.row_price TailRow.mixedA hm (fun i => by simp [h18 i]) hr hs)
    (fun i _ => hs i)

omit [Finite G] in
theorem single_tail (hm : ∀ i, 15 ≤ (H i).index) (h18 : ∀ i, (H i).index ≠ 18)
    (hr : ∀ i, ¬7 ∣ (H i).index → ByList [6] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [2,3] t) : Margin n H β :=
  W.charged single_charge (W.row_price TailRow.oneA hm (fun i => by simp [h18 i]) hr hs)
    (fun i _ => hs i)

theorem double_tail (hm : ∀ i, 15 ≤ (H i).index) (h18 : ∀ i, (H i).index ≠ 18)
    (h15 : (∀ i, (H i).index ≠ 15) ∨ (∀ i, (H i).index ≠ 21))
    (hr : ∀ i, ¬7 ∣ (H i).index → ByList [6,15] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [3,10] t) : Margin n H β := by
  refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
  rcases h15 with h | h
  · have hu := W.row_price TailRow.twoDouble hm (fun i => by simp [h i,h18 i]) hr hs
    exact (add_le_add_left hu _).trans (by decide +kernel)
  have hu := W.row_price TailRow.threeDouble hm (fun i => by simp [h i,h18 i]) hr hs
  exact (add_le_add_left hu _).trans (by decide +kernel)

omit [Finite G] in
theorem triple_tail (hm : ∀ i, 15 ≤ (H i).index) (h18 : ∀ i, (H i).index ≠ 18)
    (h15 : (∀ i, (H i).index ≠ 15) ∨ (∀ i, (H i).index ≠ 42))
    (hr : ∀ i, ¬7 ∣ (H i).index → ByList [6,10,15] (H i).index)
    (hs : ∀ i t, (H i).index = 7*t → ByList [6,10,15] t) : Margin n H β := by
  refine W.charged triple_charge ?_ (fun i _ => hs i)
  rcases h15 with h | h
  · exact (W.row_price TailRow.tripleA hm (fun i => by simp [h i]) hr hs).trans (by decide +kernel)
  exact (W.row_price TailRow.tripleB hm (fun i => by simp [h18 i,h i]) hr hs).trans (by decide +kernel)

end HerzogSchonheim.Exponents.Pack
