module

public import HerzogSchonheim.Contacts
import all HerzogSchonheim.FiberBound
import all HerzogSchonheim.UnionIncrement
import Mathlib.Tactic.Linarith

/-! # Incremental upper estimates for the arithmetic volume of a family -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {c : Box}
    {ι : Type v} {S : Finset ι} {H : ι → Subgroup G} {g : ι → G}

noncomputable def vol (c : Box) (H : ι → Subgroup G) (S : Finset ι) :=
  (Nat.card G:ℚ) * density c S (fun i => (H i).index)
def pieces (H : ι → Subgroup G) (g : ι → G) (i : ι) : Piece G := ⟨H i,g i⟩
def covered (H : ι → Subgroup G) (g : ι → G) (S : Finset ι) :=
  {x : G | ∃ i ∈ S, x ∈ g i • (H i : Set G)}

theorem valid_iff : Valid c H g S ↔ vol c H S ≤ ((covered H g S).ncard:ℚ) := by
  have he : (covered H g S).ncard = (univ.filter fun x => ∃ i ∈ S, x ∈ g i • (H i : Set G)).card := by
    exact count_pred (fun x => ∃ i ∈ S, x ∈ g i • (H i : Set G))
  unfold Valid vol
  rw [he,← sum_boole]
  have hf (x : G) : flag (∃ i ∈ S, x ∈ g i • (H i : Set G)) =
      if ∃ i ∈ S, x ∈ g i • (H i : Set G) then 1 else 0 := by
    by_cases h : ∃ i ∈ S, x ∈ g i • (H i : Set G) <;> simp [flag,h]
  simp_rw [hf]

omit [Fintype G] in
theorem covered_insert (H : ι → Subgroup G) (g : ι → G) (S : Finset ι) (i : ι) :
    covered H g (insert i S) = covered H g S ∪ (pieces H g i).set := by
  ext x
  simp [covered,pieces,Piece.set,or_comm]

theorem vol_step (hc : Scheme c (Nat.card G)) {i j : ι} (hj : j ∈ S)
    {b : ℕ} (hd : b ∣ Nat.card G)
    (h1 : Implies c b (H i).index) (h2 : Implies c b (H j).index) :
    vol c H (insert i S) + ((Nat.card G / b : ℕ):ℚ) ≤ (Nat.card (H i):ℚ) + vol c H S := by
  let P (k : ι) (x : Point) := Pass c (H k).index x
  have he := congrArg (avg c) (funext (inc_identity P i S))
  rw [avg_add,avg_add] at he
  have ha := hc.2 _ (H i).index_dvd_card
  rw [show avg c (fun x => flag (P i x)) = ((H i).index:ℚ)⁻¹ from
    (prob_pass ha.1).trans ha.2] at he
  have hu : ((Nat.card G / b : ℕ):ℚ) ≤ (Nat.card G:ℚ) *
      avg c (fun x => flag (P i x ∧ ∃ k ∈ S, P k x)) := by
    have hb := hc.2 b hd
    rw [Nat.cast_div hd (Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd Nat.card_pos).ne'),
      div_eq_mul_inv,← hb.2,← prob_pass hb.1]
    exact mul_le_mul_of_nonneg_left
      (avg_mono (fun x => flag_mono fun hx => ⟨h1 x hx,j,hj,h2 x hx⟩)) (Nat.cast_nonneg _)
  have he' := congrArg ((Nat.card G:ℚ) * ·) he
  simp only [mul_add,inv_index_eq,mul_div_cancel₀ _ (show (Nat.card G:ℚ) ≠ 0 from
    Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at he'
  exact le_trans (add_le_add le_rfl hu) he'.le

theorem vol_gcd (hc : Scheme c (Nat.card G)) {i j : ι} (hj : j ∈ S) :
    vol c H (insert i S) + (((Nat.card (H i)).gcd (Nat.card (H j)) : ℕ):ℚ) ≤
      (Nat.card (H i):ℚ) + vol c H S := by
  let b := Nat.lcm (H i).index (H j).index
  have hd : b ∣ Nat.card G := Nat.lcm_dvd (H i).index_dvd_card (H j).index_dvd_card
  have hp := Nat.pos_of_dvd_of_pos hd Nat.card_pos
  refine le_trans (add_le_add le_rfl (Nat.cast_le.mpr ?_)) (vol_step hc hj hd
    (fun x => pass_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hp
      (Nat.dvd_lcm_left _ _) x)
    (fun x => pass_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hp
      (Nat.dvd_lcm_right _ _) x))
  let m := (Nat.card (H i)).gcd (Nat.card (H j))
  have hm : 0 < m := Nat.gcd_pos_of_pos_left _ Nat.card_pos
  rw [Nat.le_div_iff_mul_le hp,mul_comm]
  apply Nat.le_of_dvd Nat.card_pos
  have hd' : m ∣ Nat.card G := (Nat.gcd_dvd_left _ _).trans (H i).card_subgroup_dvd_card
  change b * m ∣ Nat.card G
  rw [mul_comm,← Nat.dvd_div_iff_mul_dvd hd']
  apply Nat.lcm_dvd
  · rw [Nat.dvd_div_iff_mul_dvd hd',mul_comm,← (H i).index_mul_card]
    exact Nat.mul_dvd_mul dvd_rfl (Nat.gcd_dvd_left _ _)
  rw [Nat.dvd_div_iff_mul_dvd hd',mul_comm,← (H j).index_mul_card]
  exact Nat.mul_dvd_mul dvd_rfl (Nat.gcd_dvd_right _ _)

end HerzogSchonheim.Exponents
