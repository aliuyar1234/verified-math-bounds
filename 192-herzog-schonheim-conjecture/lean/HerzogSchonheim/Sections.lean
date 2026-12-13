module

public import HerzogSchonheim.PrimeStep

/-! # Multiplication along a subnormal series

The subgroup in a section is formed in the upper group. Normality is
needed there only. In particular no common normality of the entire
series in the ambient group is assumed.
-/

@[expose] public section
namespace HerzogSchonheim

variable {G : Type*} [Group G]

/-- Index of the image of U intersected with B, in the section B/A. -/
noncomputable def sectionIndex (U A B : Subgroup G) : ℕ :=
  (U.subgroupOf B ⊔ A.subgroupOf B).index

theorem sectionIndex_eq (U A B : Subgroup G) [(A.subgroupOf B).Normal] :
    sectionIndex U A B =
    ((U.subgroupOf B).map (QuotientGroup.mk' (A.subgroupOf B))).index := by
  rw [Subgroup.index_map, (QuotientGroup.mk' (A.subgroupOf B)).range_eq_top_of_surjective (QuotientGroup.mk'_surjective _),
    QuotientGroup.ker_mk', Subgroup.index_top, mul_one]
  rfl

theorem sectionIndex_mul [Finite G] (U : Subgroup G) {A B : Subgroup G} (h : A ≤ B)
    [(A.subgroupOf B).Normal] :
    U.relIndex A * sectionIndex U A B = U.relIndex B := by
  have he := normal_index_split (U.subgroupOf B) (A.subgroupOf B)
  rw [Subgroup.relIndex_subgroupOf h] at he
  exact he

/-- A chain with j marked steps. A mark records a section index of 504.
The arithmetic only uses this index, not the isomorphism type of the section. -/
inductive MarkedSeries (U H : Subgroup G) : Subgroup G → ℕ → Prop
  | start : MarkedSeries U H H 0
  | step {A B : Subgroup G} {j : ℕ} (prev : MarkedSeries U H A j)
      (incl : A ≤ B) (norm : (A.subgroupOf B).Normal) : MarkedSeries U H B j
  | mark {A B : Subgroup G} {j : ℕ} (prev : MarkedSeries U H A j)
      (incl : A ≤ B) (norm : (A.subgroupOf B).Normal)
      (value : sectionIndex U A B = 504) : MarkedSeries U H B (j + 1)

variable [Finite G] {U H J K : Subgroup G} {j : ℕ}

theorem MarkedSeries.dvd (h : MarkedSeries U H J j) :
    U.relIndex H * 504 ^ j ∣ U.relIndex J := by
  induction h with
  | start => simp
  | step prev incl norm ih =>
    rw [← sectionIndex_mul U incl]
    exact dvd_mul_of_dvd_left ih _
  | mark prev incl norm value ih =>
    rw [← sectionIndex_mul U incl, value, pow_succ, ← mul_assoc]
    exact Nat.mul_dvd_mul ih dvd_rfl

/-- Equation (93). Additional divisors from above J multiply the marked
steps even when they share prime factors with 504. -/
theorem marked_divisibility (series : MarkedSeries U H J j) (hh : H ≤ K) (hj : J ≤ K)
    [(H.subgroupOf K).Normal] [(J.subgroupOf K).Normal] :
    504 ^ j * sectionIndex U J K ∣ sectionIndex U H K := by
  apply Nat.dvd_of_mul_dvd_mul_left
    (show 0 < U.relIndex H from Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  rw [← mul_assoc, sectionIndex_mul U hh, ← sectionIndex_mul U hj]
  exact Nat.mul_dvd_mul series.dvd dvd_rfl

end HerzogSchonheim
