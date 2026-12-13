module

public import HerzogSchonheim.PrimeBounds
public import HerzogSchonheim.PrimeStep
public import HerzogSchonheim.LowDegree
import Mathlib.Tactic.Positivity

/-! # Reduction to disjoint families in groups of minimum degree five -/

@[expose] public section
namespace HerzogSchonheim

open Finset
open scoped Pointwise

universe u v
variable {G : Type u} [Group G] [Finite G] {ι : Type v}

/-- All proper subgroups have index at least five. -/
def MinFive (G : Type*) [Group G] :=
  ∀ A : Subgroup G, A ≠ ⊤ → 5 ≤ A.index

/-- A purely local bound. No distinctness hypothesis on the family. -/
def LocalBound (n : ℕ) : Prop :=
  ∀ {A : Type u} [Group A] [Finite A], Nat.card A ∣ n → MinFive A →
    ∀ {J : Type v} [Fintype J] (H : J → Subgroup A) (g : J → A),
      IsPartition H g → (∀ i, H i ≠ ⊤) →
      ((hits (n ^ 2) (indices H univ)).card : ℚ) ≤ (n : ℚ) ^ 2 * rate n

omit [Finite G] in
theorem PartitionOn.onSubtype {T : Finset ι} {H : ι → Subgroup G} {g : ι → G}
    (P : PartitionOn T H g) :
    IsPartition (fun i : T => H i.val) (fun i => g i.val) := by
  intro x
  obtain ⟨i, ⟨hi, hx⟩, hu⟩ := P x
  exact ⟨⟨i, hi⟩, hx, fun j hj => Subtype.ext (hu j.val ⟨j.property, hj⟩)⟩

theorem terminal_comparison {n : ℕ} (h : LocalBound.{u,v} n)
    (hd : Nat.card G ∣ n) (hG : MinFive G) :
    Comparison.{u,v} (n ^ 2) ((n : ℚ) ^ 2 * rate n) (⊤ : Subgroup G) := by
  classical
  intro I T S H g P hs
  rcases S.eq_empty_or_nonempty with h0 | h0
  · simp [h0, indices, hits, mass]
  obtain ⟨i, hi⟩ := h0
  have ht (j : I) (hj : j ∈ T) : H j ≠ ⊤ := by
    intro he
    have e : i = j := (P (g i)).unique ⟨((hs i).mp hi).1, mem_own H g i⟩
      ⟨hj, by rw [he, mem_leftCoset_iff]; trivial⟩
    exact ((hs i).mp hi).2 (by rw [e, he])
  have eq : S = T := by
    ext j
    rw [hs]
    exact and_iff_left_of_imp fun hj hle => ht j hj (top_unique hle)
  subst S
  have pm : mass H T = 1 := by
    unfold mass
    rw [← T.sum_attach]
    exact P.onSubtype.mass
  rw [pm, mul_one]
  have hi' : indices H T = indices (fun i : T => H i.val) univ := by
    ext d
    simp [indices]
  rw [hi']
  exact h hd hG _ _ P.onSubtype (fun j => ht j.val j.property)

theorem local_to_global {n : ℕ} (h : LocalBound.{u,v} n) (hd : Nat.card G ∣ n) :
    ∃ L : Subgroup G, L.index.primeFactors ⊆ {2,3} ∧
      Comparison.{u,v} (n ^ 2) ((n : ℚ) ^ 2 * rate n) L := by
  induction he : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ k ih =>
    by_cases hmin : MinFive G
    · exact ⟨⊤, by simp, terminal_comparison h hd hmin⟩
    unfold MinFive at hmin
    push Not at hmin
    obtain ⟨A, ha, hu⟩ := hmin
    obtain ⟨N, hN, hp, hsmall⟩ := low_degree_step A ha (by omega)
    have hlt : Nat.card N < Nat.card G := by
      conv_rhs => rw [← N.index_mul_card]
      exact lt_mul_of_one_lt_left Nat.card_pos hp.one_lt
    obtain ⟨L, hl, hcomp⟩ := ih _ (hlt.trans_eq he) (G := N)
      (N.card_subgroup_dvd_card.trans hd) rfl
    refine ⟨L.map N.subtype, ?_, hcomp.extend hp (by rw [sq]; exact dvd_mul_of_dvd_left hd _)⟩
    rw [Subgroup.index_map_subtype, Nat.primeFactors_mul Subgroup.index_ne_zero_of_finite hp.ne_zero,
      hp.primeFactors]
    refine union_subset hl (singleton_subset_iff.mpr ?_)
    simp only [mem_insert, mem_singleton]
    have := hp.two_le
    omega

theorem repetition_of_local {n : ℕ} (hn : 1 < n) (hd : Nat.card G ∣ n)
    (h : LocalBound.{u,v} n) [Fintype ι] (hc : 2 ≤ Fintype.card ι)
    {H : ι → Subgroup G} {g : ι → G} (P : IsPartition H g) :
    Repeated H := by
  classical
  refine of_no_index_two (fun m => m ∣ n) (fun he _ hm => he.trans hm) ?_ hd hc P
  intro A _ _ ha J _ hk U a p hi hm
  obtain ⟨L, hl, hcomp⟩ := local_to_global h ha
  let S := univ.filter (fun i => ¬L ≤ U i)
  have hs : S.Nonempty := by
    by_contra ht
    have hall (i : J) : (U i).index ∣ L.index := by
      apply Subgroup.index_dvd_of_le
      by_contra hle
      exact ht ⟨i, mem_filter.mpr ⟨mem_univ _, hle⟩⟩
    have hcard : L.index.primeFactors.card ≤ 2 :=
      (card_le_card hl).trans (by decide)
    exact (p.rate_lt hk hi hm (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hall).not_ge
      (rate_two hcard)
  have pd (d : ℕ) (hmem : d ∈ indices U S) : d ∣ n := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
    exact (U i).index_dvd_card.trans ha
  have hlo := strict_atoms hn (hs.image (fun i => (U i).index)) pd
  rw [sum_image hi.injOn] at hlo
  have po : PartitionOn univ U a := by simpa [PartitionOn, IsPartition] using p
  exact hlo.not_ge (hcomp univ S U a po (fun i => mem_filter))

end HerzogSchonheim
