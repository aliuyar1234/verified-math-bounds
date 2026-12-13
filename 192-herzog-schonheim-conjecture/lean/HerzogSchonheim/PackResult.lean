module

public import HerzogSchonheim.PackLarge
public import HerzogSchonheim.PackTen
public import HerzogSchonheim.PackFourteen
public import HerzogSchonheim.PackTiny
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The four-prime portion of a disjoint family -/

public section
namespace HerzogSchonheim.Exponents.Pack
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} {β : ℚ} (W : Pack n H g β)
include W

theorem price (hn : ∀ i, (H i).index = 8 → ¬HasSevenFactor (H i)) : Margin n H β := by
  by_cases h : ∃ i, (H i).index = 7
  · obtain ⟨i,hi⟩ := h
    exact W.seven hi
  push Not at h
  by_cases h8 : ∃ i, (H i).index = 8
  · obtain ⟨i,hi⟩ := h8
    exact W.eight hi (hn i hi)
  push Not at h8
  by_cases h9 : ∃ i, (H i).index = 9
  · obtain ⟨i,hi⟩ := h9
    exact W.nine hi (nine_active W.min hi)
  push Not at h9
  by_cases h10 : ∃ i, (H i).index = 10
  · obtain ⟨i,hi⟩ := h10
    by_cases ha : 7 ∣ (H i).normalCore.index
    · exact W.ten hi ha
    exact W.inactive_ten hi ha
  push Not at h10
  have hn (p : ℕ) (hp : p.Prime) (hl : 7 < p) (i : ι) : (H i).index ≠ p := by
    intro he
    have := W.primes (i := i) _ hp (by rw [he])
    omega
  have hm (i : ι) : 12 ≤ (H i).index := by
    have := W.min _ (W.proper i)
    have := h i
    have := h8 i
    have := h9 i
    have := h10 i
    have := hn 11 (by decide) (by decide) i
    omega
  by_cases h12 : ∃ i, (H i).index = 12
  · obtain ⟨i,hi⟩ := h12
    exact False.elim (W.missing 11 (by decide) ((twelve_eleven W.min hi).trans
      ((H i).normalCore.index_dvd_card.trans W.div)))
  push Not at h12
  have hm' (i : ι) : 14 ≤ (H i).index := by
    have := hm i
    have := h12 i
    have := hn 13 (by decide) (by decide) i
    omega
  by_cases h14 : ∃ i, (H i).index = 14
  · obtain ⟨i,hi⟩ := h14
    exact W.fourteen hi hm'
  push Not at h14
  exact W.large fun i => by have := hm' i;have := h14 i;omega

end HerzogSchonheim.Exponents.Pack
