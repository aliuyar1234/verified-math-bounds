module

public import HerzogSchonheim.FiveSection
import Mathlib.GroupTheory.Transfer

/-! # Transfer on triples over an eight-point quotient -/

public section
namespace HerzogSchonheim
open Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {A N : Subgroup G} [N.Normal]

theorem small_central (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (hs : Nat.card N < 7) : N ≤ center G := by
  let : MulAction G N := MulAction.compHom N (MulAut.conjNormal (H := N))
  intro z hz
  let w : N := ⟨z,hz⟩
  have ht : stabilizer G w = ⊤ := by
    by_contra hn
    have hh := hG _ hn
    rw [index_stabilizer] at hh
    exact hs.not_ge (hh.trans (Set.ncard_le_card _))
  apply mem_center_iff.mpr
  intro g
  have hh : MulAut.conjNormal g w = w :=
    mem_stabilizer_iff.mp (show g ∈ stabilizer G w by rw [ht];trivial)
  have he : g*z*g⁻¹ = z := congrArg Subtype.val hh
  exact mul_inv_eq_iff_eq_mul.mp he

theorem no_central_triples (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (hs : Nat.card N < 7) (ha : A.index = 24) (hc : (A ⊔ N).index = 8) : False := by
  let C := A ⊔ N
  have hl : A ≤ C := le_sup_left
  have hn := small_central hG hs
  have hnorm : (A.subgroupOf C).Normal := (normal_subgroupOf_iff_le_normalizer hl).mpr
    (sup_le le_normalizer (hn.trans (center_le_normalizer _)))
  have ht : Nat.card (C ⧸ A.subgroupOf C) = 3 := by
    have he := relIndex_mul_index hl
    change C.index = 8 at hc
    rw [hc,ha] at he
    change A.relIndex C = 3
    omega
  have hcyc := isCyclic_of_prime_card (p := 3) ht
  let : CommGroup (C ⧸ A.subgroupOf C) := IsCyclic.commGroup
  let f := QuotientGroup.mk' (A.subgroupOf C)
  let t := MonoidHom.transfer f
  have hk : t.ker = ⊤ := by
    by_contra hf
    have hh := hG _ hf
    rw [index_ker] at hh
    have hx := Nat.card_le_card_of_injective _ t.range.subtype_injective
    omega
  have hh : ¬N ≤ A := fun h => by rw [sup_of_le_left h,ha] at hc;contradiction
  obtain ⟨z,hz,ha'⟩ := Set.not_subset.mp hh
  let w : C := ⟨z,(show N ≤ C from le_sup_right) hz⟩
  have hpow (k : ℕ) (g : G) (_ : g⁻¹*z^k*g ∈ C) : g⁻¹*z^k*g = z^k := by
    rw [mem_center_iff.mp (hn (N.pow_mem hz k)) g⁻¹, mul_assoc,inv_mul_cancel,mul_one]
  have hw : f w ^ C.index = 1 := by
    have hu := MonoidHom.mem_ker.mp (show z ∈ t.ker by rw [hk];trivial)
    rw [show t = _ from rfl,MonoidHom.transfer_eq_pow f z hpow] at hu
    rw [← map_pow]
    exact hu
  have ho : orderOf (f w) = 1 := Nat.eq_one_of_dvd_coprimes
    (show Nat.Coprime C.index (Nat.card (C ⧸ A.subgroupOf C)) by rw [ht,show C.index = 8 from hc];decide)
    (orderOf_dvd_of_pow_eq_one hw) (_root_.orderOf_dvd_natCard _)
  exact ha' ((QuotientGroup.eq_one_iff w).mp (orderOf_eq_one_iff.mp ho))

theorem no_three_section (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 24) (hc : (A ⊔ N).index = 8)
    (hn : ((A.subgroupOf N).normalCore.map N.subtype).Normal) : False := by
  let D := (A.subgroupOf N).normalCore.map N.subtype
  let f := QuotientGroup.mk' D
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective D
  have hmin (U : Subgroup (G ⧸ D)) (hu : U ≠ ⊤) : 7 ≤ U.index := by
    rw [← index_comap_of_surjective U hf]
    exact hG _ fun h => hu (index_eq_one.mp ((index_comap_of_surjective U hf).symm.trans (index_eq_one.mpr h)))
  have hle : D ≤ A := by
    rintro _ ⟨z,hz,rfl⟩
    exact (A.subgroupOf N).normalCore_le hz
  have hk : f.ker = D := QuotientGroup.ker_mk' _
  have he : Nat.card (N.map f) = (A.subgroupOf N).normalCore.index := by
    rw [← relIndex_ker,hk,relIndex,subgroupOf,show D = (A.subgroupOf N).normalCore.map N.subtype from rfl,
      comap_map_eq_self_of_injective N.subtype_injective]
  have h3 : (A.subgroupOf N).index = 3 := by
    have hh := normal_index_split A N
    rw [ha,hc] at hh
    change A.relIndex N = 3
    omega
  have hsmall : Nat.card (N.map f) < 7 := by
    rw [he]
    exact (Nat.le_of_dvd (Nat.factorial_pos _) (A.subgroupOf N).index_normalCore_dvd_factorial_index).trans_lt
      (by rw [h3];decide)
  have ht : (N.map f).Normal := Normal.map (inferInstance : N.Normal) f hf
  exact no_central_triples (A := A.map f) hmin hsmall
    ((index_map_eq A hf (hk.le.trans hle)).trans ha)
    (by rw [← Subgroup.map_sup,index_map_eq _ hf (hk.le.trans (hle.trans le_sup_left)),hc])

end HerzogSchonheim

