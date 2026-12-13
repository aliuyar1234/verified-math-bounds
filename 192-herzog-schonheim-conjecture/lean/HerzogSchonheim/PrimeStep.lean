module

public import HerzogSchonheim.Fiber
public import HerzogSchonheim.Merge
public import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.FieldSimp

/-! # The fiber bound for a series of prime-order factors -/

@[expose] public section
namespace HerzogSchonheim

open Finset
open scoped Pointwise

universe u v
variable {G : Type u} [Group G] {ι : Type v}

/-- A partition indexed by the members of a finite set. -/
def PartitionOn (T : Finset ι) (H : ι → Subgroup G) (g : ι → G) : Prop :=
  ∀ x : G, ∃! i, i ∈ T ∧ x ∈ g i • (H i : Set G)

/-- Distinct indices of a subfamily, with multiplicities discarded. -/
noncomputable def indices (H : ι → Subgroup G) (S : Finset ι) :=
  S.image fun i => (H i).index

noncomputable def mass (H : ι → Subgroup G) (S : Finset ι) : ℚ :=
  ∑ i ∈ S, ((H i).index : ℚ)⁻¹

/-- The arithmetic union of active parts is bounded by c times their mass.
This definition allows repeated indices in intermediate fibers. -/
def Comparison (M : ℕ) (c : ℚ) (L : Subgroup G) : Prop :=
  ∀ {I : Type v} (T S : Finset I) (H : I → Subgroup G) (g : I → G),
    PartitionOn T H g → (∀ i, i ∈ S ↔ i ∈ T ∧ ¬L ≤ H i) →
    ((hits M (indices H S)).card : ℚ) ≤ c * mass H S

variable {N : Subgroup G} {H : ι → Subgroup G} {g : ι → G} {T : Finset ι}

theorem PartitionOn.restrict (P : PartitionOn T H g) (N : Subgroup G) (x : G)
    [DecidablePred (Touch H g N x)] :
    ∃ r : ι → N, PartitionOn (T.filter (Touch H g N x)) (fun i => (H i).subgroupOf N) r := by
  let r (i : ι) : N := if h : Touch H g N x i then Classical.choose h else 1
  have he (n : N) (i : ι) :
      i ∈ T.filter (Touch H g N x) ∧ n ∈ r i • ((H i).subgroupOf N : Set N) ↔
      i ∈ T ∧ x * n.val ∈ g i • (H i : Set G) := by
    by_cases h : Touch H g N x i
    · have h' : x * (r i).val ∈ g i • (H i : Set G) := by
        simpa only [r, dite_eq_left h] using Classical.choose_spec h
      simp only [mem_filter, h, and_true, slice_mem N x h' n]
    · simp [h, show x * n.val ∉ g i • (H i : Set G) from fun e => h ⟨n, e⟩]
  refine ⟨r, fun n => ?_⟩
  simp_rw [he]
  exact P _

theorem mem_index_hits {S : Finset ι} {M t : ℕ} :
    t ∈ hits M (indices H S) ↔ t < M ∧ ∃ i ∈ S, (H i).index ∣ t := by
  simp [mem_hits, indices]

theorem normal_index_split [Finite G] (A N : Subgroup G) [N.Normal] :
    A.relIndex N * (A ⊔ N).index = A.index := by
  have h := Subgroup.relIndex_mul_index (show N ≤ A ⊔ N from le_sup_right)
  rw [Subgroup.relIndex_sup_right] at h
  apply mul_right_cancel₀ (show N.index ≠ 0 from Subgroup.index_ne_zero_of_finite)
  calc
    _ = (A.relIndex N * N.index) * (A ⊔ N).index := by ac_rfl
    _ = (N.relIndex A * A.index) * (A ⊔ N).index := by
      rw [← Subgroup.index_inf, ← Subgroup.index_inf, inf_comm]
    _ = A.index * N.index := by rw [← h]; ac_rfl

theorem touch_iff (i : ι) [N.Normal] (x : G) :
    Touch H g N x i ↔ (g i)⁻¹ * x ∈ H i ⊔ N := by
  rw [Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨n, hn⟩
    rw [mem_leftCoset_iff, ← mul_assoc] at hn
    exact ⟨_, hn, _, N.inv_mem n.property, mul_inv_cancel_right _ _⟩
  · rintro ⟨y, hy, z, hz, he⟩
    refine ⟨⟨z⁻¹, N.inv_mem hz⟩, ?_⟩
    rw [mem_leftCoset_iff, ← mul_assoc, ← he]
    simpa using hy

theorem across [Finite G] [N.Normal] (hq : N.index.Prime) {A : Subgroup G}
    (h : ¬A ≤ N) : A ⊔ N = ⊤ ∧ (A.subgroupOf N).index = A.index := by
  have he : A ⊔ N = ⊤ := (Subgroup.isCoatom_of_index_prime hq).2 _
    (lt_of_le_of_ne le_sup_right (fun e => h (le_sup_left.trans e.ge)))
  have ht := normal_index_split A N
  rw [he, Subgroup.index_top, mul_one] at ht
  exact ⟨he, ht⟩

theorem within {i : ι} [N.Normal] (h : H i ≤ N) (x : G ⧸ N) :
    Touch H g N x.out i ↔ x = (g i : G ⧸ N) := by
  rw [touch_iff, sup_of_le_right h, ← QuotientGroup.eq]
  have e : (x.out : G ⧸ N) = x := Quotient.out_eq' x
  rw [e, eq_comm]


open scoped Classical in
theorem split_mass [Finite G] [N.Normal] [Fintype (G ⧸ N)] (hq : N.index.Prime)
    (S : Finset ι) (H : ι → Subgroup G) (g : ι → G) :
    ∑ x : G ⧸ N, mass (fun i => (H i).subgroupOf N) (S.filter (Touch H g N x.out)) =
      (N.index : ℚ) * mass H S := by
  classical
  unfold mass
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : H i ≤ N
  · have hi : ((H i).subgroupOf N).index * N.index = (H i).index := Subgroup.relIndex_mul_index h
    simp_rw [within h]
    rw [sum_ite_eq' _ (QuotientGroup.mk (g i)), ite_eq_left (mem_univ _), ← hi, Nat.cast_mul]
    have hn : (N.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
    field_simp
  · have hh (x : G ⧸ N) : Touch H g N x.out i := by
      rw [touch_iff, (across hq h).1]
      trivial
    simp only [hh, ite_true, (across hq h).2, sum_const, card_univ, nsmul_eq_mul,
      N.index_eq_card, Nat.card_eq_fintype_card]

open scoped Classical in
theorem split_hits [Finite G] [N.Normal] [Fintype (G ⧸ N)] (hq : N.index.Prime)
    {M : ℕ} (hm : Nat.card G ∣ M) (S : Finset ι) (H : ι → Subgroup G) (g : ι → G) :
    N.index * (hits M (indices H S)).card ≤
      ∑ x : G ⧸ N, (hits M (indices (fun i => (H i).subgroupOf N)
        (S.filter (Touch H g N x.out)))).card := by
  classical
  let B := hits M (indices H (S.filter (fun i => ¬H i ≤ N)))
  refine merge_step hq.pos (by rw [N.index_eq_card, Nat.card_eq_fintype_card])
    (N.index_dvd_card.trans hm) _ B _ (filter_subset _ _) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hl, i, hi, hd⟩ := mem_index_hits.mp hy
    exact mem_index_hits.mpr ⟨hl, i, (mem_filter.mp hi).1, hd⟩
  · intro x y hy
    obtain ⟨hl, i, hi, hd⟩ := mem_index_hits.mp hy
    obtain ⟨hi', h⟩ := mem_filter.mp hi
    have ha := across hq h
    refine mem_index_hits.mpr ⟨hl, i, mem_filter.mpr ⟨hi', ?_⟩, ha.2.symm ▸ hd⟩
    rw [touch_iff, ha.1]
    trivial
  · intro y hy hB
    obtain ⟨hl, i, hi, hd⟩ := mem_index_hits.mp hy
    have h : H i ≤ N := by
      by_contra ht
      exact hB (mem_index_hits.mpr ⟨hl, i, mem_filter.mpr ⟨hi, ht⟩, hd⟩)
    refine ⟨(Subgroup.index_dvd_of_le h).trans hd, (g i : G ⧸ N), ?_⟩
    intro z hz hzy
    constructor
    · refine mem_index_hits.mpr ⟨hz, i, mem_filter.mpr ⟨hi, (within h _).mpr rfl⟩, ?_⟩
      have hh := Nat.modEq_zero_iff_dvd.mp ((hzy.of_dvd ((H i).index_dvd_card.trans hm)).trans
        (Nat.modEq_zero_iff_dvd.mpr hd))
      rw [← Subgroup.relIndex_mul_index h, mul_comm _ N.index] at hh
      exact Nat.dvd_of_mul_dvd_mul_left hq.pos hh
    · intro hzB
      obtain ⟨_, j, hj, hjz⟩ := mem_index_hits.mp hzB
      apply hB
      refine mem_index_hits.mpr ⟨hl, j, hj, ?_⟩
      exact Nat.modEq_zero_iff_dvd.mp ((hzy.symm.of_dvd ((H j).index_dvd_card.trans hm)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hjz _)))

theorem Comparison.extend [Finite G] [N.Normal] (hq : N.index.Prime)
    {M : ℕ} {c : ℚ} (hm : Nat.card G ∣ M) {L : Subgroup N}
    (hL : Comparison.{u,v} M c L) : Comparison.{u,v} M c (L.map N.subtype) := by
  classical
  let := Fintype.ofFinite (G ⧸ N)
  intro I T S H g P hs
  have he (x : G ⧸ N) :
      ((hits M (indices (fun i => (H i).subgroupOf N) (S.filter (Touch H g N x.out)))).card : ℚ)
      ≤ c * mass (fun i => (H i).subgroupOf N) (S.filter (Touch H g N x.out)) := by
    obtain ⟨r, hr⟩ := P.restrict N x.out
    apply hL _ _ _ _ hr
    intro i
    simp only [mem_filter, hs, Subgroup.map_le_iff_le_comap, Subgroup.subgroupOf, and_right_comm]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hq.pos : (0 : ℚ) < N.index)
  have hc := split_hits hq hm S H g
  have hs' := sum_le_sum (s := univ) (fun x _ => he x)
  rw [← mul_sum, split_mass hq, mul_left_comm] at hs'
  refine le_trans ?_ hs'
  exact_mod_cast hc

end HerzogSchonheim
