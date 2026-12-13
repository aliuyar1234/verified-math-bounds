module

public import HerzogSchonheim.PackTables
public import HerzogSchonheim.PackRow
public import HerzogSchonheim.PackTiny
public import HerzogSchonheim.EighteenActive

/-! # Charging the actions of degrees sixteen through twenty -/

public section
namespace HerzogSchonheim.Exponents.Pack
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} {β : ℚ} (W : Pack n H g β)
include W

omit [Fintype ι] in
theorem active_eighteen {i : ι} (hi : (H i).index = 18) : 7 ∣ (H i).normalCore.index := by
  by_contra hn
  apply eighteen_active W.min hi
  intro q hq h
  have hh := hq.dvd_factorial.mp (h.trans (H i).index_normalCore_dvd_factorial_index)
  have he := (by decide : ∀ q ∈ Icc 2 18, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨
    q = 11 ∨ q = 13 ∨ q = 17) _ (mem_Icc.mpr ⟨hq.two_le,by omega⟩) hq
  have hd := h.trans ((H i).normalCore.index_dvd_card.trans W.div)
  have h13 : q ≠ 13 := by
    rintro rfl
    exact W.missing 17 (by decide) ((active_interval (by decide) h (by omega) (by omega)
      (by decide) (by omega)).trans W.div)
  have h7 : q ≠ 7 := fun e => hn (e ▸ h)
  have h11 : q ≠ 11 := fun e => W.missing 11 (by decide) (e ▸ hd)
  have h17 : q ≠ 17 := fun e => W.missing 17 (by decide) (e ▸ hd)
  omega

theorem eighteen (hm : ∀ j, 15 ≤ (H j).index) {i : ι} (hi : (H i).index = 18)
    (h15 : ∀ j, (H j).index ≠ 15) (h16 : ∀ j, (H j).index ≠ 16) : Margin n H β := by
  obtain ⟨C,hC,hc⟩ := W.pair_blocks (.inl hi) (W.active_eighteen hi)
  have hh (j : ι) : 9 ∣ (H j).index ∨ 84 ∣ (H j).index ∨ 16 ∣ (H j).index := by
    by_cases h : i = j
    · rw [← h,hi];decide
    exact eighteen_blocks W.min hi hC (by omega) (W.disjoint h)
  refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
  have hu := W.row_price TailRow.eighteen hm (by intro j;simp [h15 j,h16 j]) (by
    intro j h
    have := hh j
    simp [ByList,or_and_right,exists_or]
    omega) (by
    intro j t h
    have := hh j
    simp [ByList,or_and_right,exists_or]
    omega)
  exact (add_le_add_left hu _).trans (by decide +kernel)

theorem twenty (hm : ∀ j, 15 ≤ (H j).index) {i : ι} (hi : (H i).index = 20)
    (ha : 7 ∣ (H i).normalCore.index)
    (ho : ∀ j, (H j).index ∉ [15,16,18]) : Margin n H β := by
  obtain ⟨C,hC,hc⟩ := W.pair_blocks (.inr hi) ha
  have hh (j : ι) : 10 ∣ (H j).index ∨ 45 ∣ (H j).index ∨ 42 ∣ (H j).index ∨
      16 ∣ (H j).index := by
    by_cases h : i = j
    · rw [← h,hi];decide
    exact twenty_blocks W.min hi hC (by omega) ha (W.disjoint h)
  refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
  have hu := W.row_price TailRow.twenty hm ho (by
    intro j h
    have := hh j
    simp [ByList,or_and_right,exists_or]
    omega) (by
    intro j t h
    have := hh j
    simp [ByList,or_and_right,exists_or]
    omega)
  exact (add_le_add_left hu _).trans (by decide +kernel)

theorem sixteen (hm : ∀ j, 15 ≤ (H j).index) {i : ι} (hi : (H i).index = 16)
    (ha : 7 ∣ (H i).normalCore.index) (h15 : ∀ j, (H j).index ≠ 15) : Margin n H β := by
  have ho : ∀ j, (H j).index ∉ [15] := by intro j;simp [h15 j]
  refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
  by_cases hp : IsPreprimitive G (G ⧸ H i)
  · have hh (j : ι) : 8 ∣ (H j).index ∨ 20 ∣ (H j).index ∨ 30 ∣ (H j).index := by
      by_cases h : i = j
      · rw [← h,hi];decide
      exact primitive_sixteen hi ha hp (W.disjoint h)
    have hu := W.row_price TailRow.sixteenPrim hm ho (by
      intro j _
      simpa [ByList,or_and_right,exists_or] using hh j) (by
      intro j t h
      have := hh j
      simp [ByList,or_and_right,exists_or]
      omega)
    exact (add_le_add_left hu _).trans (by decide +kernel)
  have hu := W.row_price TailRow.sixteenPairs hm ho (by
    intro j h
    by_cases he : i = j
    · rw [← he,hi];decide
    have := sixteen_blocks W.min hi hp (W.disjoint he)
    exact ⟨8,by simp,by omega⟩) (by
    intro j t h
    have := W.pow_all Nat.prime_two (k := 4) hi j
    exact ⟨2,by simp,by omega⟩)
  exact (add_le_add_left hu _).trans (by decide +kernel)

end HerzogSchonheim.Exponents.Pack
