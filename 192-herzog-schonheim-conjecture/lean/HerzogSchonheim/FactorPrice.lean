module

public import HerzogSchonheim.EightRows
import all HerzogSchonheim.EightRows
import all HerzogSchonheim.DistantDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The price when a seven-point quotient factors through an eight-point action -/

public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ}

theorem factor_price (P : IsPartition H g) (ht : ∀ i, H i ≠ ⊤)
    (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    (hn : 0 < n) (hp : 210^8 ∣ n) (hdiv : Nat.card G ∣ n) (hr : 113/500 ≤ rate n)
    {i : ι} (hi : (H i).index = 8) (hf : HasSevenFactor (H i)) : DistantPrice n H := by
  by_cases hh : ∃ j, (H j).index = 14
  · obtain ⟨j,hj⟩ := hh
    exact distant_eight P ht hG hn hp hr hi hj
  push Not at hh
  let Z := univ.filter (fun k => Mark (H k))
  let D := indices H Z
  let M := if 28 ∈ D then D.erase 70 else D
  let β := mass H Z
  have hb : 0 ≤ β := sum_nonneg fun _ _ => by positivity
  have hm : M ⊆ D := by unfold M;split;exact erase_subset _ _;exact Subset.rfl
  have hd (d : ℕ) (h : d ∈ M) : d ∣ n ∧ 14 ∣ d ∧ 7 * (d:ℚ)⁻¹ ≤ β := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hm h)
    have hmark : Mark (H j) := (mem_filter.mp hj).2
    have hij : i ≠ j := by intro e;subst j;have := hmark.dvd;omega
    have he : 2 ∣ (H j).index := by
      by_contra hn
      apply P.not_coprime hij
      rw [hi]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hn).pow_left 3
    exact ⟨(H j).index_dvd_card.trans hdiv,(by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd
      he hmark.dvd,mark_mass P hG hmark⟩
  have h14 : 14 ∉ M := by
    intro h
    obtain ⟨j,_,hj⟩ := mem_image.mp (hm h)
    exact hh _ hj
  have h70 (h : 28 ∈ M) : 70 ∉ M := by
    have hu := hm h
    simp [M,hu]
  have hw := eight_rows hn hp hr hb hd h14 h70
  have he (d : ℕ) (h : d ∈ D) (x) (hx : Pass (theta n) d x) :
      ∃ j ∈ M, Pass (theta n) j x := by
    unfold M
    split
    next hu =>
      by_cases he : d = 70
      · subst d
        exact ⟨28,mem_erase.mpr ⟨by decide,hu⟩,
          theta_implies n (by decide) (by decide) (by decide +kernel) x hx⟩
      exact ⟨d,mem_erase.mpr ⟨he,h⟩,hx⟩
    exact ⟨d,h,hx⟩
  have h10 := (by decide : 10 ∣ 210^8).trans hp
  have hm' : density (theta n) D id ≤ cost n M := by
    have hu := theta_le_cost (d := id) (S := M) hn h10 (fun d h => (hd d h).1)
    rw [image_id] at hu
    refine le_trans ?_ hu
    apply avg_mono
    intro x
    apply flag_mono
    rintro ⟨d,h,hx⟩
    exact he _ h _ hx
  have hu : density (theta n) (indices H univ) id ≤ cost n (insert 8 M) := by
    have hv := theta_le_cost (d := id) (S := insert 8 M) hn h10 (by
      intro d h
      rcases mem_insert.mp h with rfl | h
      · exact (by decide : 8 ∣ 210^8).trans hp
      exact (hd d h).1)
    rw [image_id] at hv
    refine le_trans ?_ hv
    apply avg_mono
    intro x
    apply flag_mono
    rintro ⟨d,h,hx⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    by_cases hj : Mark (H j)
    · obtain ⟨u,hu,hx'⟩ := he (H j).index (mem_image.mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩) x hx
      exact ⟨u,mem_insert_of_mem hu,hx'⟩
    have h8 : 8 ∣ (H j).index := by
      by_cases h : i = j
      · rw [← h,hi]
      exact marked_eight hG hi hf hj (P.disjoint h)
    exact ⟨8,mem_insert_self _ _,pass_dvd (by decide) (by have := hG _ (ht j);omega) h8 x hx⟩
  change density (theta n) (indices H univ) id + 69/100 * density (theta n) D id ≤
    3/4 * rate n * (1 + 69/100 * β)
  linarith only [hu,hm',hw,hr,mul_le_mul_of_nonneg_right hr hb]

end HerzogSchonheim.Exponents
