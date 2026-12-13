module

public import HerzogSchonheim.SectionGap
import all HerzogSchonheim.HalfOrbit

/-! # A second invariant translate through the same point -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] [IsPretransitive G X]
    {B : Subgroup G} {x : X}

omit [Finite G] in
theorem second_through (hG : ∀ U : Subgroup G, U ≠ ⊤ → 8 ≤ U.index)
    (hb : B.index = 30 ∨ B.index = 32 ∨ B.index = 40)
    (hs : Nat.card X = 2*(orbit B x).ncard)
    (Q : Sylow 13 B) {y : orbit B x} (hy : y ∈ fixedPoints Q (orbit B x)) :
    ∃ a : G, a • orbit B x ≠ orbit B x ∧ y.val ∈ a • orbit B x ∧
      ∀ q : Q, q.val.val • (a • orbit B x) = a • orbit B x := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let s := orbit B x
  let A := stabilizer G y.val
  let D := stabilizer G s
  have hBD : B ≤ D := fun b h => mem_stabilizer_iff.mpr (smul_orbit (⟨b,h⟩ : B) _)
  have he : orbit D y.val = s := by
    refine Set.Subset.antisymm (in_fixed_set (show D ≤ stabilizer G s from le_rfl) y.property) ?_
    intro z hz
    obtain ⟨b,hb⟩ := mem_orbit_trans hz (mem_orbit_symm.mp y.property)
    exact ⟨⟨_,hBD b.property⟩,hb⟩
  have hidx : D.index = 2*(orbit A s).ncard := by
    have hh := index_inf (H := A) (K := D)
    rw [inf_comm,index_inf] at hh
    have h1 : A.relIndex D = s.ncard := by rw [show A = _ from rfl,relIndex,
      stabilizer_subgroupOf,index_stabilizer,he]
    have h2 : D.relIndex A = (orbit A s).ncard := by rw [show D = _ from rfl,relIndex,
      stabilizer_subgroupOf,index_stabilizer]
    have h3 : A.index = 2*s.ncard := (index_stabilizer_of_transitive G y.val).trans hs
    rw [h1,h2,h3] at hh
    have hp : 0 < s.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩
    exact Nat.eq_of_mul_eq_mul_left hp (by rw [← hh];ac_rfl)
  have hl := hG D (by intro h;rw [h,index_top] at hidx;omega)
  have hd := index_dvd_of_le hBD
  have hmod : ¬ (orbit A s).ncard ≡ 1 [MOD 13] := by
    have hu := Nat.le_of_dvd (show 0 < B.index by omega) hd
    exact (by decide : ∀ k ∈ Finset.Icc 4 20, ∀ b ∈ [30,32,40], 2*k ∣ b → ¬k ≡ 1 [MOD 13])
      _ (Finset.mem_Icc.mpr (by omega)) _ (by simpa using hb) (by rwa [← hidx])
  let f : Q →* A := ((B.subtype).comp (Q : Subgroup B).subtype).codRestrict A
    (fun q => mem_stabilizer_iff.mpr (congrArg Subtype.val (hy q)))
  let : MulAction Q (orbit A s) := MulAction.compHom _ f
  let z : orbit A s := ⟨s,mem_orbit_self _⟩
  have hz : z ∈ fixedPoints Q (orbit A s) := fun q =>
    Subtype.ext (mem_stabilizer_iff.mp (hBD q.val.property))
  have ht : ∃ t ∈ fixedPoints Q (orbit A s), t ≠ z := by
    by_contra! h
    have hh : fixedPoints Q (orbit A s) = {z} := Set.eq_singleton_iff_unique_mem.mpr ⟨hz,h⟩
    have hm := Q.isPGroup'.card_modEq_card_fixedPoints (orbit A s)
    rw [hh,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_singleton] at hm
    exact hmod hm
  obtain ⟨t,ht,hn⟩ := ht
  obtain ⟨a,ha⟩ := t.property
  change a.val • s = t.val at ha
  refine ⟨a.val,?_,?_,?_⟩
  · exact fun h => hn (Subtype.ext (ha.symm.trans h))
  · have hh : a.val • y.val = y.val := mem_stabilizer_iff.mp a.property
    exact hh ▸ Set.smul_mem_smul_set (a := a.val) y.property
  intro q
  exact ha.symm ▸ (show q.val.val • t.val = t.val from congrArg Subtype.val (ht q))

end HerzogSchonheim

