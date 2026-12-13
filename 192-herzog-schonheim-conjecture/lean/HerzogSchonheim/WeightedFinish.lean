module

public import HerzogSchonheim.Prices
public import HerzogSchonheim.WeightedQuotient
public import HerzogSchonheim.Discount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the projected comparison and local density estimate to (92) -/

public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Fintype G] {ι : Type v}
    {H : ι → Subgroup G} {g : ι → G} {N : Subgroup G} [N.Normal]
    [Fintype (G ⧸ N)] {S : Finset ι}

theorem unit_mass {c : Box} {p : ℚ} (hc : Scheme c (Nat.card G) ∧ base c = p)
    (hs : S.Nonempty) (hi : Set.InjOn (fun i => (H i).index) S)
    (B : Comparison.{u,v} c (fun _ : Subgroup (G ⧸ N) => 1)) (g : ι → G) :
    (Nat.card G:ℚ) * (p * mass H S) <
      ∑ x : G, density c (S.filter (Touch H g N x)) (fun i => (H i).relIndex N) := by
  rw [← hc.2]
  apply distinct_mass (g := g) (N := N) hc.1 hs hi
  have ht := Comparison.upper.{u,v} (G := G) (c := c) (N := N) (w := fun _ => 1) B S H g
  exact ht

theorem theta_mass (hd : 10 ∣ Nat.card G) (hs : S.Nonempty)
    (hi : Set.InjOn (fun i => (H i).index) S)
    (B : Comparison.{u,v} (theta (Nat.card G)) (fun _ : Subgroup (G ⧸ N) => 1))
    (g : ι → G) :
    (Nat.card G:ℚ) * (3/4 * rate (Nat.card G) * mass H S) <
      ∑ x : G, density (theta (Nat.card G)) (S.filter (Touch H g N x))
        (fun i => (H i).relIndex N) :=
  unit_mass (theta_scheme Nat.card_pos hd) hs hi B g

theorem psi_mass (hd : 70 ∣ Nat.card G)
    (hi : Set.InjOn (fun i => (H i).index) S)
    {w : Subgroup (G ⧸ N) → ℚ} (B : Comparison.{u,v} (psi (Nat.card G)) w)
    (j : ι → ℕ) (g : ι → G)
    (hw : ∀ i, w ((H i ⊔ N).map (QuotientGroup.mk' N)) = (2/3:ℚ)^j i) :
    (Nat.card G:ℚ) * (5/8 * rate (Nat.card G) * ∑ i ∈ S, (2/3:ℚ)^j i / (H i).index) ≤
      ∑ x : G, density (psi (Nat.card G)) (S.filter (Touch H g N x))
        (fun i => (H i).relIndex N) := by
  obtain ⟨hc,he⟩ := psi_scheme Nat.card_pos hd
  rw [← he]
  have h : OnHeads (psi (Nat.card G)) N S H g (fun i => (2/3:ℚ)^j i) := by
    have hu := Comparison.upper B S H g
    simp_rw [hw] at hu
    exact hu
  exact discounted_mass hc hi (fun _ _ => by positivity) h

/-- The remaining estimates are on coset families in the quotient and
on genuine local densities, with the packing and level estimates separated. -/
theorem finish_from_fibers (hd : 70 ∣ Nat.card G)
    (hi : Set.InjOn (fun i => (H i).index) S)
    {w : Subgroup (G ⧸ N) → ℚ} (B : Comparison.{u,v} (psi (Nat.card G)) w)
    (j : ι → ℕ) (hw : ∀ i, w ((H i ⊔ N).map (QuotientGroup.mk' N)) = (2/3:ℚ)^j i)
    {o a : ℚ} (ho : 0 ≤ o) (ha : 0 ≤ a) (active : 0 < o+a)
    (packing : 9/100*o + 2/100*a ≤ 3/4*(1+9/10)*mass H S)
    (localBound : (∑ x : G, density (psi (Nat.card G)) (S.filter (Touch H g N x))
      (fun i => (H i).relIndex N)) ≤
      (Nat.card G:ℚ) * rate (Nat.card G) * (121/200 * mass H S))
    (levels : ∀ k : ℕ, 3/4 * mass H (S.filter fun i => k < j i) ≤
      21/10 * (1/504:ℚ)^(k+1) * (o + 5/28*a)) : False := by
  have h := (psi_mass hd hi B j g hw).trans localBound
  refine discount_contradiction S j (fun i => ((H i).index : ℚ)⁻¹) ho ha active packing ?_ levels
  have hr : 0 < (Nat.card G:ℚ) * rate (Nat.card G) := by
    rw [← totient_rate]
    exact Nat.cast_pos.mpr (Nat.totient_pos.mpr Nat.card_pos)
  apply le_of_mul_le_mul_left _ hr
  simp only [div_eq_mul_inv] at h ⊢
  refine le_trans ?_ h
  exact le_of_eq (by ring)

end HerzogSchonheim.Exponents
