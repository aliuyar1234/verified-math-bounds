module

public import HerzogSchonheim.Unmerge
public import HerzogSchonheim.KernelPrice
import all HerzogSchonheim.SolvableLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Counting in the fibers of a general normal subgroup -/

@[expose] public section
namespace HerzogSchonheim
open Finset
open scoped Pointwise Classical
universe u v
variable {G : Type u} [Group G] {ι : Type v} {M : ℕ} {N : Subgroup G}

def UnionBound (M : ℕ) (C : ℚ) (N : Subgroup G) : Prop :=
  ∀ {I : Type v} (S : Finset I) (U : I → Subgroup G) (a : I → G),
    (∀ i ∈ S, N ≤ U i) →
    (Nat.card G : ℚ) * (hits M (indices U S)).card ≤
      (M:ℚ) * C * Set.ncard {x : G | ∃ i ∈ S, x ∈ a i • (U i : Set G)}

private theorem count_pred {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Set.ncard {x | p x} = (univ.filter p).card := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact Fintype.card_subtype p

private theorem count_as_sum {α : Type*} (p : α → Prop) [DecidablePred p] (S : Finset α) :
    (S.filter p).card = ∑ x ∈ S, if p x then 1 else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]

private theorem count_rect (M : ℕ) (S : Finset ι) (U : ι → Subgroup G) (l : ι → ℕ) :
    (rectangles M S (fun i => (U i).index) l).card =
      ∑ y ∈ range M, (hits M (indices U (S.filter fun i => l i ∣ y))).card := by
  have he (y : ℕ) : hits M (indices U (S.filter fun i => l i ∣ y)) =
      (range M).filter fun x => ∃ i ∈ S, (U i).index ∣ x ∧ l i ∣ y := by
    ext x
    simp only [mem_index_hits,mem_filter,mem_range]
    grind
  simp_rw [he]
  unfold rectangles
  simp only [count_as_sum, sum_product]
  rw [sum_comm]

/-- Test only families selected from the given projections by divisibility
of their relative indices. The count takes place in G, so each coset of
the normal subgroup contributes the same number of representatives. -/
def ProjectedBound (M : ℕ) (C : ℚ) (N : Subgroup G)
    (S : Finset ι) (H : ι → Subgroup G) (g : ι → G) : Prop :=
  ∀ y < M,
    let T := S.filter fun i => (H i).relIndex N ∣ y
    let U := fun i => H i ⊔ N
    (Nat.card G : ℚ) * (hits M (indices U T)).card ≤
      (M:ℚ) * C * Set.ncard {x : G | ∃ i ∈ T, x ∈ g i • (U i : Set G)}

theorem UnionBound.project {C : ℚ} (B : UnionBound.{u,v} M C N)
    (S : Finset ι) (H : ι → Subgroup G) (g : ι → G) : ProjectedBound M C N S H g :=
  fun _ _ => B _ _ _ (fun _ _ => le_sup_right)

variable [Fintype G] [N.Normal]

private theorem general_mass (N : Subgroup G) [N.Normal] (S : Finset ι)
    (H : ι → Subgroup G) (g : ι → G) :
    ∑ x : G, mass (fun i => (H i).subgroupOf N) (S.filter (Touch H g N x)) =
      (Nat.card G : ℚ) * mass H S := by
  unfold mass
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  let U := H i ⊔ N
  have he : (univ.filter fun x : G => Touch H g N x i).card = Nat.card U := by
    rw [← count_pred]
    have eq : {x : G | Touch H g N x i} = g i • (U : Set G) := by
      ext x
      exact (touch_iff i x).trans (mem_leftCoset_iff _).symm
    rw [eq,← Nat.card_coe_set_eq]
    exact Nat.card_congr (Subgroup.leftCosetEquivSubgroup (g i))
  rw [← sum_filter,sum_const,nsmul_eq_mul,he,← normal_index_split (H i) N, Nat.cast_mul,mul_inv_rev]
  change (Nat.card U:ℚ) * ((H i).relIndex N:ℚ)⁻¹ =
    (Nat.card G:ℚ) * ((U.index : ℚ)⁻¹ * ((H i).relIndex N:ℚ)⁻¹)
  rw [inv_index_eq U,← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

private theorem general_hits {C : ℚ}
    (hm : 0 < M) (hd : Nat.card G ∣ M) (S : Finset ι) (H : ι → Subgroup G) (g : ι → G)
    (B : ProjectedBound M C N S H g) :
    (Nat.card G : ℚ) * (hits M (indices H S)).card ≤ C *
      ∑ x : G, ((hits M (indices (fun i => (H i).subgroupOf N)
        (S.filter (Touch H g N x)))).card : ℚ) := by
  let U := fun i => H i ⊔ N
  let l := fun i => (H i).relIndex N
  let V := fun i => (H i).subgroupOf N
  let T (y : ℕ) := S.filter fun i => l i ∣ y
  have he (i : ι) : (U i).index * l i = (H i).index :=
    (mul_comm _ _).trans (normal_index_split _ _)
  have hc := rectangles_bound hm S (fun i => (U i).index) l
    (by intro i _;rw [he];exact (H i).index_dvd_card.trans hd)
  simp_rw [he,count_rect] at hc
  have hd' : ((hits M (indices H S)).card : ℚ) * M ≤
      ∑ y ∈ range M, ((hits M (indices U (T y))).card : ℚ) := by
    unfold T indices
    exact_mod_cast hc
  have hf : ∑ y ∈ range M, Set.ncard {x : G | ∃ i ∈ T y, x ∈ g i • (U i : Set G)} =
      ∑ x : G, (hits M (indices V (S.filter (Touch H g N x)))).card := by
    let E (y : ℕ) (x : G) := ∃ i ∈ T y, x ∈ g i • (U i : Set G)
    have eq (x : G) : hits M (indices V (S.filter (Touch H g N x))) =
        (range M).filter fun y => E y x := by
      ext y
      simp only [mem_filter,mem_range,mem_index_hits,T,E,mem_leftCoset_iff,
        touch_iff,V,U,l,Subgroup.relIndex]
      constructor
      · rintro ⟨hy,i,⟨hi,hg⟩,hd⟩
        exact ⟨hy,i,mem_filter.mpr ⟨hi,hd⟩,hg⟩
      rintro ⟨hy,i,ht,hg⟩
      obtain ⟨hi,hd⟩ := mem_filter.mp ht
      exact ⟨hy,i,⟨hi,hg⟩,hd⟩
    simp_rw [eq,count_pred]
    simp only [count_as_sum]
    rw [sum_comm]
  have ha := sum_le_sum (s := range M) fun y hy => B y (mem_range.mp hy)
  rw [← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,hf,Nat.cast_sum,Nat.cast_sum] at ha
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0:ℚ) < M)
  rw [mul_left_comm (M:ℚ) (Nat.card G:ℚ),mul_comm (M:ℚ) ((hits M (indices H S)).card:ℚ),
    ← mul_assoc (M:ℚ) C]
  exact (mul_le_mul_of_nonneg_left hd' (by positivity)).trans ha


omit [Fintype G] in
theorem Comparison.over_family [Finite G] {c C : ℚ} {T S : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} {L : Subgroup N}
    (hL : Comparison.{u,v} M c L) (B : ProjectedBound M C N S H g)
    (hC : 0 ≤ C) (hm : 0 < M) (hd : Nat.card G ∣ M)
    (P : PartitionOn T H g) (hs : ∀ i, i ∈ S ↔ i ∈ T ∧ ¬L.map N.subtype ≤ H i) :
    ((hits M (indices H S)).card : ℚ) ≤ C*c * mass H S := by
  let := Fintype.ofFinite G
  have he (x : G) :
      ((hits M (indices (fun i => (H i).subgroupOf N) (S.filter (Touch H g N x)))).card : ℚ)
      ≤ c * mass (fun i => (H i).subgroupOf N) (S.filter (Touch H g N x)) := by
    obtain ⟨r, hr⟩ := P.restrict N x
    apply hL _ _ _ _ hr
    intro i
    simp only [mem_filter, hs, Subgroup.map_le_iff_le_comap, Subgroup.subgroupOf, and_right_comm]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr Nat.card_pos : (0 : ℚ) < Nat.card G)
  have hc := general_hits hm hd S H g B
  have hu := sum_le_sum (s := univ) (fun x _ => he x)
  rw [← mul_sum,general_mass] at hu
  refine (hc.trans (mul_le_mul_of_nonneg_left hu hC)).trans_eq ?_
  ac_rfl

omit [Fintype G] in
theorem Comparison.fiber [Finite G] {c C : ℚ} (B : UnionBound.{u,v} M C N)
    (hC : 0 ≤ C) (hm : 0 < M) (hd : Nat.card G ∣ M) {L : Subgroup N}
    (hL : Comparison.{u,v} M c L) : Comparison.{u,v} M (C*c) (L.map N.subtype) := by
  intro I T S H g P hs
  exact hL.over_family (B.project S H g) hC hm hd P hs

omit [Fintype G] in
theorem TerminalPrice.compare [Finite G] {n : ℕ} (hn : 0 < n) (hd : Nat.card G ∣ n)
    (ht : TerminalPrice.{u,v} n N) (B : UnionBound.{u,v} (n^2) 1 N) :
    Comparison.{u,v} (n^2) ((n:ℚ)^2 * rate n) N := by
  have h : Comparison.{u,v} (n^2) (1 * ((n:ℚ)^2 * rate n)) ((⊤ : Subgroup N).map N.subtype) :=
    Comparison.fiber B zero_le_one (pow_pos hn _) (by rw [sq]; exact dvd_mul_of_dvd_left hd _)
      (terminal_top hn ht)
  rw [one_mul,Subgroup.map_top,Subgroup.range_subtype] at h
  exact @h

omit [Fintype G] in
theorem IsPartition.inactive_projected [Finite G] {n : ℕ} (hn : 1 < n) (hd : Nat.card G ∣ n)
    (ht : TerminalPrice.{u,v} n N) {I : Type v} [Fintype I] {U : I → Subgroup G} {a : I → G}
    (P : IsPartition U a) (hi : Function.Injective fun i => (U i).index)
    (B : ProjectedBound (n^2) 1 N (univ.filter fun i => ¬N ≤ U i) U a) : N ≤ core U := by
  refine le_iInf fun i => Subgroup.normal_le_normalCore.mpr ?_
  by_contra he
  let S := univ.filter (fun j => ¬N ≤ U j)
  have hs : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have pd (d : ℕ) (hm : d ∈ indices U S) : d ∣ n := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    exact (U j).index_dvd_card.trans hd
  have hlo := strict_atoms hn (hs.image fun j => (U j).index) pd
  rw [sum_image hi.injOn] at hlo
  have po : PartitionOn univ U a := by simpa [PartitionOn, IsPartition] using P
  have hh : Comparison.{u,v} (n^2) ((n:ℚ)^2 * rate n) (⊤ : Subgroup N) :=
    terminal_top (by omega) ht
  have hb := Comparison.over_family hh B zero_le_one (pow_pos (by omega) _)
    (by rw [sq];exact dvd_mul_of_dvd_left hd _) po (by
      rw [Subgroup.map_top,Subgroup.range_subtype]
      exact fun _ => mem_filter)
  rw [one_mul] at hb
  exact hlo.not_ge hb

end HerzogSchonheim
