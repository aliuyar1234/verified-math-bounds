module

public import HerzogSchonheim.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Restrictions from one member of a disjoint family -/

@[expose] public section
namespace HerzogSchonheim
open Finset
open scoped Pointwise

/-- Adjoining the kernel of the action of A to B preserves disjointness. -/
theorem project_disjoint {G : Type*} [Group G] {A B : Subgroup G} {a b : G}
    (h : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    Disjoint (a • (A : Set G)) (b • ((B ⊔ A.normalCore : Subgroup G) : Set G)) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  rw [mem_leftCoset_iff] at hy
  change b⁻¹ * x ∈ B ⊔ A.normalCore at hy
  rw [Subgroup.mem_sup_of_normal_right] at hy
  obtain ⟨y,hy,z,hz,e⟩ := hy
  have he : b * y * z = x := by rw [mul_assoc, e, mul_inv_cancel_left]
  rw [← he, mem_leftCoset_iff, ← mul_assoc] at hx
  exact Set.disjoint_left.mp h ((mem_leftCoset_iff a).mpr
    ((A.mul_mem_cancel_right (A.normalCore_le hz)).mp hx)) ⟨y,hy,rfl⟩

/-- Every index has a large enough divisor supported on the primes in
each of the other permutation actions. -/
def Linked (D : Finset ℕ) : Prop :=
  ∀ m ∈ D, ∀ d ∈ D, ∃ k : ℕ, 5 ≤ k ∧ k ∣ d ∧ k ∣ m.factorial ∧
    ¬m.Coprime k ∧ (m = 8 → k ≠ 6) ∧ (m = 6 → k ≠ 8)

theorem IsPartition.linked {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} (P : IsPartition H g) (hG : MinFive G)
    (ht : ∀ i, H i ≠ ⊤) : Linked (indices H univ) := by
  intro m hm d hd
  obtain ⟨i, _, rfl⟩ := mem_image.mp hm
  obtain ⟨j, _, rfl⟩ := mem_image.mp hd
  by_cases hij : i = j
  · subst j
    have ha := hG _ (ht i)
    exact ⟨_,ha,dvd_rfl,Nat.dvd_factorial (by omega) le_rfl,
      Nat.not_coprime_of_dvd_of_dvd (by omega) (dvd_refl (H i).index) dvd_rfl,
      by omega, by omega⟩
  let B := H j ⊔ (H i).normalCore
  have he := project_disjoint (P.disjoint hij)
  have hn : B ≠ ⊤ := by
    intro eq
    exact Set.disjoint_left.mp he (mem_own H g i)
      (by change g i ∈ g j • (B : Set G); rw [eq, mem_leftCoset_iff]; trivial)
  exact ⟨B.index,hG B hn,Subgroup.index_dvd_of_le le_sup_left,
    (Subgroup.index_dvd_of_le (show (H i).normalCore ≤ B from le_sup_right)).trans
      (H i).index_normalCore_dvd_factorial_index,
    not_coprime_of_disjoint he,fun a b => no_six_eight hG b a he.symm,
    fun a b => no_six_eight hG a b he⟩

end HerzogSchonheim
