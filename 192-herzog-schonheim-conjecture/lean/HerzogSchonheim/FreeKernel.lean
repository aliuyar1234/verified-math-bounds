module

public import HerzogSchonheim.NinePartner

/-! # The block kernel acts freely on sections of pairs -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Pointwise Classical
variable {G : Type*} [Group G] {A B C : Subgroup G} {a b : G}

theorem free_kernel (h : A ≤ C) (h2 : A.relIndex C = 2)
    (ht : orbit C (QuotientGroup.mk (1:G) : G ⧸ B) = Set.univ)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    B ⊓ C.normalCore ≤ A.normalCore := by
  let x := (QuotientGroup.mk (1:G) : G ⧸ B)
  have he : stabilizer G x = B := stabilizer_quotient _
  have hx : B ⊓ C ≤ A := by
    intro u hu
    by_contra hn
    apply intransitive_of_disjoint hd.symm x
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨c,rfl⟩ := (show z ∈ orbit C x by rw [show orbit C x = _ from ht];trivial)
    by_cases hc : c.val ∈ A
    · exact ⟨⟨_,hc⟩,rfl⟩
    have hh : c.val*u ∈ A := (mul_mem_iff_of_index_two (H := A.subgroupOf C)
      h2 (a := c) (b := ⟨u,hu.2⟩)).mpr (iff_of_false hc hn)
    have hu' : u • x = x := mem_stabilizer_iff.mp (he.symm ▸ hu.1 : u ∈ stabilizer G x)
    refine ⟨⟨_,hh⟩,?_⟩
    change (c.val*u) • x = c.val • x
    rw [mul_smul,hu']
  intro g hg k
  obtain ⟨c,hc⟩ := (show k • x ∈ orbit C x by rw [show orbit C x = _ from ht];trivial)
  let u := c.val⁻¹*k
  have hu : u ∈ B := by
    rw [← he,mem_stabilizer_iff]
    change c.val • x = k • x at hc
    exact (mul_smul _ _ _).trans (inv_smul_eq_iff.mpr hc.symm)
  have hf : u*g*u⁻¹ ∈ A := hx ⟨B.mul_mem (B.mul_mem hu hg.1) (B.inv_mem hu),hg.2 u⟩
  have : (A.subgroupOf C).Normal := normal_of_index_eq_two h2
  have hh : c.val * (u*g*u⁻¹) * c.val⁻¹ ∈ A :=
    this.conj_mem (⟨_,h hf⟩ : C) hf c
  unfold u at hh
  convert hh using 1
  group

theorem section_dvd [Finite G] (h : A ≤ C) (h2 : A.relIndex C = 2)
    (ht : orbit C (QuotientGroup.mk (1:G) : G ⧸ B) = Set.univ)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    A.normalCore.relIndex C.normalCore ∣ B.index := by
  have hh := relIndex_dvd_of_le_left C.normalCore (free_kernel h h2 ht hd)
  rw [inf_relIndex_right] at hh
  apply hh.trans
  have he : B.relIndex C.normalCore * (B ⊔ C.normalCore).index = B.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero
      (show C.normalCore.relIndex B ≠ 0 from index_ne_zero_of_finite))
    rw [mul_assoc,mul_comm (B ⊔ C.normalCore).index,← relIndex_sup_right B C.normalCore,
      relIndex_mul_index le_sup_right,← index_inf,inf_comm,index_inf,mul_comm]
    rw [relIndex_sup_right]
  exact dvd_of_mul_right_eq _ he

end HerzogSchonheim
