module

public import HerzogSchonheim.WeightedBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Certifying a union one additional coset at a time -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {c : Box}
    {ι : Type v} {S : Finset ι} {H : ι → Subgroup G} {g : ι → G}

def Valid (c : Box) (H : ι → Subgroup G) (g : ι → G) (S : Finset ι) : Prop :=
  (Nat.card G:ℚ) * density c S (fun i => (H i).index) ≤
    ∑ x : G, flag (∃ i ∈ S, x ∈ g i • (H i : Set G))

def Implies (c : Box) (b d : ℕ) := ∀ x, Pass c b x → Pass c d x

theorem Valid.single (hc : Scheme c (Nat.card G)) (H : ι → Subgroup G) (g : ι → G) (i : ι) :
    Valid c H g {i} := by
  have he := hc.2 _ (H i).index_dvd_card
  simpa only [Valid,density,mem_singleton,exists_eq_left,prob_pass he.1,he.2] using
    (single_coset (H i) (g i)).le

theorem Valid.include (h : Valid c H g S) {T : Finset ι} (hs : S ⊆ T)
    (ht : ∀ i ∈ T, ∃ j ∈ S, Implies c (H i).index (H j).index) : Valid c H g T := by
  refine le_trans ?_ (h.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply avg_mono
    intro x
    apply flag_mono
    rintro ⟨i,hi,hx⟩
    obtain ⟨j,hj,hij⟩ := ht i hi
    exact ⟨j,hj,hij x hx⟩
  apply sum_le_sum
  intro x _
  apply flag_mono
  rintro ⟨i,hi,hx⟩
  exact ⟨i,hs hi,hx⟩

private theorem inc_identity {X : Type*} (p : ι → X → Prop) (i : ι) (S : Finset ι) (x : X) :
    flag (∃ j ∈ insert i S, p j x) + flag (p i x ∧ ∃ j ∈ S, p j x) =
    flag (p i x) + flag (∃ j ∈ S, p j x) := by
  rw [exists_mem_insert]
  by_cases h : p i x <;> by_cases k : ∃ j ∈ S, p j x <;> simp [flag,h,k]

theorem overlap (A B : Subgroup G) (a b : G) :
    (∑ x : G, flag (x ∈ a • (A : Set G) ∧ x ∈ b • (B : Set G))) ≤
      ((Nat.card G / Nat.lcm A.index B.index : ℕ):ℚ) := by
  let L := A ⊓ B
  by_cases h : ∃ x : G, x ∈ a • (A : Set G) ∧ x ∈ b • (B : Set G)
  · obtain ⟨x,hx,hy⟩ := h
    have hu (z : G) : z ∈ a • (A : Set G) ∧ z ∈ b • (B : Set G) ↔ z ∈ x • (L : Set G) := by
      rw [(leftCoset_eq_iff A).mpr ((mem_leftCoset_iff a).mp hx),
        (leftCoset_eq_iff B).mpr ((mem_leftCoset_iff b).mp hy)]
      simp only [mem_leftCoset_iff,SetLike.mem_coe,L,Subgroup.mem_inf]
    simp_rw [hu]
    rw [← single_coset L x,inv_index_eq,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    apply Nat.cast_le.mpr
    have hd : Nat.lcm A.index B.index ∣ L.index :=
      Nat.lcm_dvd (Subgroup.index_dvd_of_le inf_le_left) (Subgroup.index_dvd_of_le inf_le_right)
    rw [Nat.le_div_iff_mul_le (Nat.lcm_pos (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)),mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd
      (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hd)).trans_eq L.index_mul_card
  push Not at h
  have he (x : G) : ¬(x ∈ a • (A : Set G) ∧ x ∈ b • (B : Set G)) := fun hu => h x hu.1 hu.2
  simp only [flag_false _ (he _),sum_const_zero]
  positivity

theorem Valid.insert_of_budget (hc : Scheme c (Nat.card G)) (h : Valid c H g S)
    {i j : ι} (hj : j ∈ S) {b : ℕ} (hd : b ∣ Nat.card G)
    (h1 : Implies c b (H i).index) (h2 : Implies c b (H j).index)
    (budget : (∑ k ∈ S, Nat.card G / Nat.lcm (H i).index (H k).index) ≤ Nat.card G / b) :
    Valid c H g (insert i S) := by
  let P (k : ι) (x : Point) := Pass c (H k).index x
  let Q (k : ι) (x : G) := x ∈ g k • (H k : Set G)
  have he := congrArg (avg c) (funext (inc_identity P i S))
  rw [avg_add,avg_add] at he
  have ha := hc.2 _ (H i).index_dvd_card
  rw [show avg c (fun x => flag (P i x)) = ((H i).index:ℚ)⁻¹ from
    (prob_pass ha.1).trans ha.2] at he
  have he' := congrArg (fun f : G → ℚ => ∑ x, f x) (funext (inc_identity Q i S))
  rw [sum_add_distrib,sum_add_distrib,show (∑ x, flag (Q i x)) =
    (Nat.card G:ℚ) * ((H i).index:ℚ)⁻¹ from (single_coset _ _).symm] at he'
  have hu : ((Nat.card G / b : ℕ):ℚ) ≤ (Nat.card G:ℚ) *
      avg c (fun x => flag (P i x ∧ ∃ k ∈ S, P k x)) := by
    have hb := hc.2 b hd
    rw [Nat.cast_div hd (Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd Nat.card_pos).ne'),
      div_eq_mul_inv,← hb.2,← prob_pass hb.1]
    exact mul_le_mul_of_nonneg_left
      (avg_mono (fun x => flag_mono fun hx => ⟨h1 x hx,j,hj,h2 x hx⟩)) (Nat.cast_nonneg _)
  have hv : (∑ x, flag (Q i x ∧ ∃ k ∈ S, Q k x)) ≤ ((Nat.card G / b : ℕ):ℚ) := by
    refine le_trans ?_ (Nat.cast_le.mpr budget)
    rw [Nat.cast_sum]
    refine le_trans (b := ∑ x : G, ∑ k ∈ S, flag (Q i x ∧ Q k x)) ?_ ?_
    · apply sum_le_sum
      intro x _
      by_cases hh : ∃ k ∈ S, Q k x
      · obtain ⟨k,hk,hx⟩ := hh
        refine le_trans (flag_mono fun h => ⟨h.1,hx⟩)
          (single_le_sum (f := fun k => flag (Q i x ∧ Q k x)) ?_ hk)
        intro k _
        unfold flag
        split <;> simp
      simp only [hh,and_false,flag_false _ not_false]
      exact sum_nonneg fun k _ => by unfold flag;split <;> simp
    rw [sum_comm]
    exact sum_le_sum fun k _ => overlap _ _ _ _
  unfold Valid density at h ⊢
  unfold P at he hu
  unfold Q at he' hv
  linarith only [h,hu,hv,he',congrArg ((Nat.card G:ℚ) * ·) he]

end HerzogSchonheim.Exponents
