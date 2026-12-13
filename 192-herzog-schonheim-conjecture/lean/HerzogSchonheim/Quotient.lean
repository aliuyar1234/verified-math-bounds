module

public import Challenge
public import Mathlib.GroupTheory.CosetCover

/-! # Descent to the finite quotient by the common core -/

public section

namespace HerzogSchonheim

open scoped Pointwise

universe u v
variable {G : Type u} [Group G] {ι : Type v} {H : ι → Subgroup G} {g : ι → G}

theorem repeated_iff : Repeated H ↔ ¬Function.Injective (fun i => (H i).index) := by
  simp [Repeated, Function.Injective, and_comm]

theorem IsPartition.disjoint (P : IsPartition H g) {i j : ι} (h : i ≠ j) :
    Disjoint (g i • (H i : Set G)) (g j • (H j : Set G)) :=
  Set.disjoint_left.mpr fun {x} hi hj => h ((P x).unique hi hj)

theorem IsPartition.cover (P : IsPartition H g) [Fintype ι] :
    ⋃ i ∈ (Finset.univ : Finset ι), g i • (H i : Set G) = Set.univ := by
  ext x
  simpa using (P x).exists

theorem mem_own (H : ι → Subgroup G) (g : ι → G) (i : ι) :
    g i ∈ g i • (H i : Set G) :=
  ⟨1, (H i).one_mem, mul_one _⟩

theorem IsPartition.part_finiteIndex (P : IsPartition H g) [Fintype ι] (i : ι) :
    (H i).FiniteIndex := by
  classical
  have hc := Subgroup.leftCoset_cover_filter_FiniteIndex P.cover
  have hm := hc.ge (Set.mem_univ (g i))
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
  obtain ⟨hj', hx⟩ := Set.mem_iUnion.mp hj
  have e : j = i := (P (g i)).unique hx (mem_own H g i)
  exact e ▸ (Finset.mem_filter.mp hj').2

theorem IsPartition.finite_core (P : IsPartition H g) [Fintype ι] :
    Finite (G ⧸ core H) := by
  apply Subgroup.finiteIndex_iff_finite_quotient.mp
  apply Subgroup.finiteIndex_iInf
  intro i
  have := P.part_finiteIndex i
  infer_instance

theorem core_le (H : ι → Subgroup G) (i : ι) : core H ≤ H i :=
  (iInf_le (fun j => (H j).normalCore) i).trans (H i).normalCore_le

/-- Descend through any surjection whose kernel is contained in every part subgroup. -/
theorem IsPartition.map {Q : Type*} [Group Q] (P : IsPartition H g)
    (f : G →* Q) (hf : Function.Surjective f) (h : ∀ i, f.ker ≤ H i) :
    IsPartition (fun i => (H i).map f) (fun i => f (g i)) := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  have mem (i : ι) : f x ∈ f (g i) • ((H i).map f : Set Q) ↔ x ∈ g i • (H i : Set G) := by
    rw [mem_leftCoset_iff, mem_leftCoset_iff, ← map_inv, ← map_mul]
    change (g i)⁻¹ * x ∈ ((H i).map f).comap f ↔ _
    rw [Subgroup.comap_map_eq, sup_of_le_left (h i)]
    rfl
  simpa only [mem] using P x

theorem IsPartition.descend (P : IsPartition H g) (N : Subgroup G) [N.Normal]
    (h : ∀ i, N ≤ H i) :
    IsPartition (fun i => (H i).map (QuotientGroup.mk' N)) (fun i => QuotientGroup.mk' N (g i)) ∧
    ∀ i, ((H i).map (QuotientGroup.mk' N)).index = (H i).index := by
  have hk (i : ι) : (QuotientGroup.mk' N).ker ≤ H i := by
    rw [QuotientGroup.ker_mk']
    exact h i
  exact ⟨P.map _ (QuotientGroup.mk'_surjective N) hk,
    fun i => (H i).index_map_eq (QuotientGroup.mk'_surjective N) (hk i)⟩

theorem IsPartition.quotient_bound [Fintype ι] (P : IsPartition H g)
    (hc : 2 ≤ Fintype.card ι) (hd : Function.Injective (fun i => (H i).index))
    {n : ℕ} (ht : FiniteHS.{u,v} n) :
    n < (Nat.card (G ⧸ core H)).primeFactors.card := by
  have := P.finite_core
  obtain ⟨pq, he⟩ := P.descend _ (core_le H)
  by_contra! h
  obtain ⟨i, j, hij, heq⟩ := ht h hc _ _ pq
  exact hij (hd ((he i).symm.trans (heq.trans (he j))))

/-- The two headline statements are equivalent at their original universes. -/
theorem theorem94_iff_corollary941 : Theorem94.{u,v} ↔ Corollary941.{u,v} := by
  constructor
  · intro ht G _ ι _ hc H g P hd
    exact ⟨P.finite_core, P.quotient_bound hc hd ht⟩
  · intro ht G _ _ hn ι _ hc H g P
    rw [repeated_iff]
    intro hd
    have hq := (ht hc H g P hd).2
    have hdvd : Nat.card (G ⧸ core H) ∣ Nat.card G := (core H).index_dvd_card
    have hp := Finset.card_le_card (Nat.primeFactors_mono hdvd Nat.card_pos.ne')
    omega

end HerzogSchonheim
