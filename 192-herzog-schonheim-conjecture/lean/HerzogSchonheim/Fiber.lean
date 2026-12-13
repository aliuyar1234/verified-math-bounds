module

public import HerzogSchonheim.Partition

/-! # Restriction to one fiber, and elimination of index two -/

@[expose] public section

namespace HerzogSchonheim

open scoped Pointwise

universe u v
variable {G : Type u} [Group G] {ι : Type v} {H : ι → Subgroup G} {g : ι → G}

/-- A part meets the fiber with representative x. -/
def Touch (H : ι → Subgroup G) (g : ι → G) (N : Subgroup G) (x : G) (i : ι) : Prop :=
  ∃ n : N, x * n.val ∈ g i • (H i : Set G)

theorem slice_mem (N : Subgroup G) (x : G) {i : ι} {r : N}
    (hr : x * r.val ∈ g i • (H i : Set G)) (n : N) :
    n ∈ r • ((H i).subgroupOf N : Set N) ↔ x * n.val ∈ g i • (H i : Set G) := by
  rw [mem_leftCoset_iff] at hr
  rw [mem_leftCoset_iff, mem_leftCoset_iff]
  change r.val⁻¹ * n.val ∈ H i ↔ (g i)⁻¹ * (x * n.val) ∈ H i
  rw [← (H i).mul_mem_cancel_left hr]
  simp [mul_assoc]

/-- Every nonempty slice is a coset of the same intersection subgroup,
regardless of the fiber representative. -/
theorem IsPartition.slice (P : IsPartition H g) (N : Subgroup G) (x : G) :
    ∃ r : {i // Touch H g N x i} → N,
      IsPartition (fun i => (H i.val).subgroupOf N) r := by
  let r : {i // Touch H g N x i} → N := fun i => Classical.choose i.property
  have hm (i : {i // Touch H g N x i}) (n : N) :
      n ∈ r i • ((H i.val).subgroupOf N : Set N) ↔ x * n.val ∈ g i.val • (H i.val : Set G) :=
    slice_mem N x (Classical.choose_spec i.property) n
  refine ⟨r, fun n => ?_⟩
  obtain ⟨i, hi, hu⟩ := P (x * n.val)
  let j : {i // Touch H g N x i} := ⟨i, n, hi⟩
  exact ⟨j, (hm j n).mpr hi, fun k hk => Subtype.ext (hu k.val ((hm k n).mp hk))⟩

theorem IsPartition.fiber_mass [Fintype ι] [Finite G] (P : IsPartition H g)
    (N : Subgroup G) (x : G) [DecidablePred (Touch H g N x)] :
    ∑ i : {i // Touch H g N x i}, ((H i.val).relIndex N : ℚ)⁻¹ = 1 := by
  obtain ⟨_, hr⟩ := P.slice N x
  exact hr.mass

theorem IsPartition.fiber_not_coprime [Finite G] (P : IsPartition H g)
    {N : Subgroup G} {x : G} {i j : ι} (h : i ≠ j)
    (hi : Touch H g N x i) (hj : Touch H g N x j) :
    ¬((H i).relIndex N).Coprime ((H j).relIndex N) := by
  obtain ⟨_, hr⟩ := P.slice N x
  exact hr.not_coprime (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun e => h (congrArg Subtype.val e))

/-- The complementary fiber to a part of index two carries the remaining
partition, with every index divided by two. -/
theorem IsPartition.complement (P : IsPartition H g) {i : ι}
    (hi : (H i).index = 2) :
    ∃ r : {j // j ≠ i} → H i,
      IsPartition (fun j => (H j.val).subgroupOf (H i)) r ∧
      ∀ j : {j // j ≠ i}, ((H j.val).subgroupOf (H i)).index * 2 = (H j.val).index := by
  obtain ⟨a, ha, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.mp hi
  let x := g i * a
  have in_other (y : G) : x⁻¹ * y ∈ H i ↔ y ∉ g i • (H i : Set G) := by
    rw [mem_leftCoset_iff, show x = g i * a from rfl, mul_inv_rev, mul_assoc,
      Subgroup.mul_mem_iff_of_index_two hi, (H i).inv_mem_iff]
    simp [ha]
  have located {j : ι} (hj : j ≠ i) {y : G} (hy : y ∈ g j • (H j : Set G)) :
      x⁻¹ * y ∈ H i := (in_other y).mpr (Set.disjoint_left.mp (P.disjoint hj) hy)
  have incl (j : {j // j ≠ i}) : H j.val ≤ H i := by
    intro y hy
    have hg := located j.property (mem_own H g j.val)
    have hgy := located j.property (y := g j.val * y) ⟨y, hy, rfl⟩
    rw [← mul_assoc, (H i).mul_mem_cancel_left hg] at hgy
    exact hgy
  let r : {j // j ≠ i} → H i := fun j =>
    ⟨x⁻¹ * g j.val, located j.property (mem_own H g j.val)⟩
  have hm (j : {j // j ≠ i}) (n : H i) :
      n ∈ r j • ((H j.val).subgroupOf (H i) : Set (H i)) ↔ x * n.val ∈ g j.val • (H j.val : Set G) := by
    apply slice_mem
    simpa [r] using mem_own H g j.val
  refine ⟨r, fun n => ?_, fun j => hi ▸ Subgroup.relIndex_mul_index (incl j)⟩
  obtain ⟨j, hj, hu⟩ := P (x * n.val)
  have hji : j ≠ i := by
    rintro rfl
    exact (in_other _).mp (by simp) hj
  exact ⟨⟨j, hji⟩, (hm ⟨j, hji⟩ n).mpr hj, fun k hk => Subtype.ext (hu k.val ((hm k n).mp hk))⟩

end HerzogSchonheim

public section
namespace HerzogSchonheim
universe u v
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι] {H : ι → Subgroup G} {g : ι → G}

/-- Minimal counterexample principle. The admissibility condition on the
order need only be inherited by divisors. -/
theorem of_no_index_two (C : ℕ → Prop)
    (mono : ∀ {m n}, m ∣ n → 0 < n → C n → C m)
    (step : ∀ {A : Type u} [Group A] [Finite A], C (Nat.card A) →
      ∀ {J : Type v} [Fintype J], 2 ≤ Fintype.card J →
        ∀ {U : J → Subgroup A} {a : J → A}, IsPartition U a →
          Function.Injective (fun i => (U i).index) → (∀ i, 3 ≤ (U i).index) → False)
    [Finite G] (hG : C (Nat.card G)) (hc : 2 ≤ Fintype.card ι) (P : IsPartition H g) :
    Repeated H := by
  classical
  rw [repeated_iff]
  intro hd
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing G ι with
  | _ n ih =>
    by_cases h : ∀ i, 3 ≤ (H i).index
    · exact step hG hc P hd h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hi' : (H i).index = 2 := by have := P.one_lt_index hc i; omega
    obtain ⟨r, pr, he⟩ := P.complement hi'
    let J := {j // j ≠ i}
    have hj : Fintype.card J = n - 1 := by
      change Fintype.card {j // ¬ j = i} = _
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]
    have hsmall : Fintype.card J < n := by omega
    have hlarge : 2 ≤ Fintype.card J := by
      by_contra! hle
      have : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨j, hj', _⟩ := pr 1
      have ht : (H j.val).subgroupOf (H i) = ⊤ := by
        apply top_unique
        intro y _
        obtain ⟨k, hk, _⟩ := pr (r j * y)
        rw [show k = j from Subsingleton.elim (α := J) _ _, mem_leftCoset_iff,
          inv_mul_cancel_left] at hk
        exact hk
      have e := he j
      rw [ht, Subgroup.index_top, one_mul] at e
      exact j.property (hd (e.symm.trans hi'.symm))
    have hC := mono (H i).card_subgroup_dvd_card Nat.card_pos hG
    refine ih _ hsmall hC hlarge pr ?_ rfl
    intro j k e
    apply Subtype.ext
    apply hd
    exact (he j).symm.trans ((congrArg (· * 2) e).trans (he k))

end HerzogSchonheim
