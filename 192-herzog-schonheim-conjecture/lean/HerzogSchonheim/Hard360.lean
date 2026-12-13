module

public import HerzogSchonheim.Volumes
public import HerzogSchonheim.ThreeFour
import Mathlib.Tactic.Linarith

/-! # The volume bounds for the residual shapes -/

public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {c : Box}
    {ι : Type v} {S : Finset ι} {H : ι → Subgroup G} {g : ι → G}

private theorem initial (hc : Scheme c (Nat.card G)) (H : ι → Subgroup G) (i : ι) :
    vol c H {i} = (Nat.card (H i):ℚ) := by
  have he := hc.2 _ (H i).index_dvd_card
  simp only [vol,density,mem_singleton,exists_eq_left,prob_pass he.1,he.2,inv_index_eq]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

omit [Fintype G] in
private theorem covered_three (H : ι → Subgroup G) (g : ι → G) (i j k : ι) :
    covered H g {k,j,i} = Piece.Trio (pieces H g i) (pieces H g j) (pieces H g k) := by
  rw [covered_insert,covered_insert]
  simp [Piece.Trio,show covered H g {i} = (pieces H g i).set by ext;simp [covered,pieces,Piece.set]]

theorem three_cost (hc : Scheme c (Nat.card G)) (H : ι → Subgroup G) (i j k : ι) :
    vol c H {k,j,i} + (((Nat.card (H i)).gcd (Nat.card (H j)) : ℕ):ℚ) +
    (((Nat.card (H i)).gcd (Nat.card (H k)) : ℕ):ℚ) ≤
    (Nat.card (H i):ℚ) + Nat.card (H j) + Nat.card (H k) := by
  have hj := vol_gcd (H := H) hc (i := j) (mem_singleton_self i)
  have hk := vol_gcd (H := H) hc (i := k) (j := i) (S := {j,i}) (by simp)
  rw [initial hc,Nat.gcd_comm (Nat.card (H j))] at hj
  rw [Nat.gcd_comm (Nat.card (H k))] at hk
  linarith

theorem three_valid (hc : Scheme c (Nat.card G)) (half : NoHalf G)
    (H : ι → Subgroup G) (g : ι → G) {i j k : ι}
    (h : Piece.Shape (Nat.card (H i)) (Nat.card (H j)) (Nat.card (H k))) :
    Valid c H g {k,j,i} := by
  have hu := Piece.three (pieces H g i) (pieces H g j) (pieces H g k) h half
  rw [← covered_three H g i j k] at hu
  have ht := Nat.cast_le (α := ℚ) |>.mpr hu
  simp only [Piece.size,pieces,Nat.cast_add] at ht
  rw [valid_iff]
  linarith only [ht,three_cost hc H i j k]

theorem four_valid [IsSimpleGroup G] (hg : Nat.card G = 360)
    (hc : Scheme c (Nat.card G)) (half : NoHalf G)
    (H : ι → Subgroup G) (g : ι → G) {i j k l : ι}
    (h : Piece.Shape (Nat.card (H i)) (Nat.card (H j)) (Nat.card (H k)))
    (hk : Nat.card (H k) ≠ 10) (hl : Nat.card (H l) = 5 ∨ Nat.card (H l) = 10)
    {t : ι} (ht : t ∈ ({k,j,i} : Finset ι)) {b : ℕ} (hd : b ∣ Nat.card G)
    (h1 : Implies c b (H l).index) (h2 : Implies c b (H t).index)
    (hb : 2 * (Nat.card (H l) / 5) ≤ Nat.card G / b) :
    Valid c H g {l,k,j,i} := by
  have hu := Piece.four (A := pieces H g i) (B := pieces H g j) (C := pieces H g k)
    (D := pieces H g l) hg half h hk hl
  rw [← covered_three H g i j k,← covered_insert] at hu
  have hw := Nat.cast_le (α := ℚ) |>.mpr hu
  have hh := Nat.cast_le (α := ℚ) |>.mpr hb
  simp only [Piece.size,pieces,Nat.cast_add,Nat.cast_mul] at hw hh
  rw [valid_iff]
  linarith only [hw,hh,three_cost hc H i j k,vol_step hc ht hd h1 h2]

end HerzogSchonheim.Exponents
