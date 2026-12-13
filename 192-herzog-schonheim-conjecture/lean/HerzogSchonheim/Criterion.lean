module

public import HerzogSchonheim.Density
public import HerzogSchonheim.Fiber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A general Euler-product criterion for index repetition -/

public section
namespace HerzogSchonheim
open Finset

/-- Arithmetic contradiction for a partition without indices one or two.
The modulus may be any common multiple of the indices. -/
theorem mass_obstruction {n : ℕ} {D : Finset ℕ} (hn : 0 < n)
    (hD : D.Nonempty) (hd : ∀ d ∈ D, d ∣ n) (hmin : ∀ d ∈ D, 3 ≤ d)
    (hc : ∀ d ∈ D, ∀ e ∈ D, ¬d.Coprime e)
    (hw : ∑ d ∈ D, (d : ℚ)⁻¹ = 1) (hr : 1 / 3 ≤ rate n) : False := by
  obtain ⟨d₀, hd₀⟩ := hD
  have hn' : 1 < n := lt_of_lt_of_le (by have := hmin d₀ hd₀; omega : 1 < d₀)
    (Nat.le_of_dvd hn (hd d₀ hd₀))
  have hN := pow_pos hn 2
  have hd' (d : ℕ) (h : d ∈ D) : d ∣ n ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left (hd d h) _
  have low := strict_atoms hn' ⟨d₀, hd₀⟩ hd
  rw [hw, mul_one] at low
  have hscale := mul_le_mul_of_nonneg_left hr (sq_nonneg (n : ℚ))
  by_cases hev : 2 ∣ n
  · by_cases he : ∀ d ∈ D, 2 ∣ d
    · have h2 : 2 ∉ D := fun h => by have := hmin _ h; omega
      have divs (d : ℕ) (h : d ∈ insert 2 D) : d ∣ n := by
        rcases mem_insert.mp h with rfl | h
        · exact hev
        · exact hd d h
      have ev (d : ℕ) (h : d ∈ insert 2 D) : 2 ∣ d := by
        rcases mem_insert.mp h with rfl | h
        · exact dvd_rfl
        · exact he d h
      have lo := strict_atoms hn' (insert_nonempty 2 D) divs
      rw [sum_insert h2, hw, Nat.cast_ofNat] at lo
      have bound := hits_spacing (D := insert 2 D) (k := 2) hN
        (fun d h => by rw [sq]; exact dvd_mul_of_dvd_left (divs d h) _)
        (fun d h e h' => ⟨2, le_rfl, ev d h, ev e h'⟩)
      have bound' : 2 * ((hits (n ^ 2) (insert 2 D)).card : ℚ) ≤ (n : ℚ) ^ 2 :=
        by exact_mod_cast bound
      linarith
    · push Not at he
      obtain ⟨s, hs, hs2⟩ := he
      have h2s := (Nat.prime_two.coprime_iff_not_dvd.mpr hs2).mul_dvd_of_dvd_of_dvd hev (hd s hs)
      have hsrate := rate_anti h2s hn
      have ub := hits_exclude (D := D) (hd' s hs) (hc s hs)
      rw [rate_twice hs2, Nat.cast_pow] at ub
      linarith [mul_le_mul_of_nonneg_left hsrate (sq_nonneg (n : ℚ))]
  · have ub : 3 * (hits (n ^ 2) D).card ≤ n ^ 2 := by
      apply hits_spacing hN hd'
      intro d h e h'
      obtain ⟨p, hp, hpd, hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hc d h e h')
      have h2 : p ≠ 2 := fun eq => hev (eq ▸ hpd.trans (hd d h))
      exact ⟨p, by have := hp.two_le; omega, hpd, hpe⟩
    have ub' : 3 * ((hits (n ^ 2) D).card : ℚ) ≤ (n : ℚ) ^ 2 := by exact_mod_cast ub
    linarith

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
  {H : ι → Subgroup G} {g : ι → G}

theorem IsPartition.rate_lt (P : IsPartition H g) (hc : 2 ≤ Fintype.card ι)
    (hinj : Function.Injective (fun i => (H i).index)) (hmin : ∀ i, 3 ≤ (H i).index)
    {n : ℕ} (hn : 0 < n) (hd : ∀ i, (H i).index ∣ n) : rate n < 1 / 3 := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let D := univ.image fun i => (H i).index
  have hd' : ∀ d ∈ D, d ∣ n := by
    intro d h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact hd i
  have hm : ∀ d ∈ D, 3 ≤ d := by
    intro d h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact hmin i
  have hp : ∀ d ∈ D, ∀ e ∈ D, ¬d.Coprime e := by
    intro d h e h'
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    obtain ⟨j, _, rfl⟩ := mem_image.mp h'
    by_cases ij : i = j
    · subst j
      exact Nat.not_coprime_of_dvd_of_dvd (P.one_lt_index hc i) dvd_rfl dvd_rfl
    exact P.not_coprime ij
  have hw : ∑ d ∈ D, (d : ℚ)⁻¹ = 1 := by
    rw [show D = _ from rfl, sum_image hinj.injOn]
    exact P.mass
  exact lt_of_not_ge (mass_obstruction hn (univ_nonempty.image _) hd' hm hp hw)

/-- Covers every group with |G| ≤ 3 φ(|G|), with no bound on its prime count. -/
theorem repetition_of_rate (hr : 1 / 3 ≤ rate (Nat.card G)) (hc : 2 ≤ Fintype.card ι)
    (P : IsPartition H g) : Repeated H := by
  refine of_no_index_two (fun n => 1 / 3 ≤ rate n)
    (fun h hn hr' => hr'.trans (rate_anti h hn)) ?_ hr hc P
  intro A _ _ hA J _ hk U a p hi hm
  exact (p.rate_lt hk hi hm Nat.card_pos (fun i => (U i).index_dvd_card)).not_ge hA

end HerzogSchonheim
