module

public import HerzogSchonheim.SevenOver

/-! # Marking by seven-point actions of order prime to five -/

@[expose] public section
namespace HerzogSchonheim
open MulAction Equiv Perm Subgroup
open scoped Pointwise Classical
variable {G : Type*} [Group G] [Finite G] {A B : Subgroup G} {a b : G}

def Mark (Y : Subgroup G) : Prop :=
  ∃ U : Subgroup G, Y ≤ U ∧ U.index = 7 ∧ ¬5 ∣ U.normalCore.index

omit [Finite G] in
theorem Mark.dvd (h : Mark B) : 7 ∣ B.index := by
  obtain ⟨U,hu,he,_⟩ := h
  exact he ▸ index_dvd_of_le hu

theorem Mark.of_disjoint (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 8) (hb : B.index = 14) (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    Mark B := eight_fourteen hG ha hb hd

theorem Mark.of_image (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 7) (h5 : ¬5 ∣ A.normalCore.index) (hd : 7 ∣ (B ⊔ A.normalCore).index) :
    Mark B := by
  let X := G ⧸ A
  let := Fintype.ofFinite X
  let := Classical.typeDecidableEq X
  have hc : Nat.card X = 7 := ha
  have hn : A ≠ ⊤ := by intro h;rw [h,index_top] at ha;omega
  have hpr : IsPreprimitive G X := primitive_of_min (by decide : Nat.Prime 7) hG hn (by omega)
  let f := toPermHom G X
  let e : MulActionHom (⇑f.rangeRestrict) X X := ⟨id,fun _ _ => rfl⟩
  have hpr' : IsPreprimitive f.range X := IsPreprimitive.of_surjective (f := e) Function.surjective_id
  have he : A.normalCore.index = Nat.card f.range := by rw [normalCore_eq_ker,index_ker]
  let π := f.rangeRestrict
  have hsur : Function.Surjective π := f.rangeRestrict_surjective
  have hi (V : Subgroup f.range) : (V.comap π).index = V.index := index_comap_of_surjective V hsur
  have hmin (V : Subgroup f.range) (hv : V ≠ ⊤) : 7 ≤ V.index := by
    rw [← hi]
    apply hG
    intro ht
    exact hv (index_eq_one.mp ((hi V).symm.trans (index_eq_one.mpr ht)))
  have hk : π.ker = A.normalCore := by
    rw [normalCore_eq_ker]
    exact MonoidHom.ker_rangeRestrict f
  have hi' : 7 ∣ (B.map π).index := by
    rwa [B.index_map,π.range_eq_top_of_surjective hsur,index_top,mul_one,hk]
  obtain ⟨U,hU,h7⟩ := seven_over f.range hc (by rwa [← he]) hmin _ hi'
  have hu : A.normalCore ≤ U.comap π := hk ▸ U.ker_le_comap π
  exact ⟨U.comap π,map_le_iff_le_comap.mp hU,(hi U).trans h7,
    fun h => h5 (h.trans (index_dvd_of_le (normal_le_normalCore.mpr hu)))⟩

theorem unmarked_full (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 7) (h5 : ¬5 ∣ A.normalCore.index) (hb : ¬ Mark B) :
    A.relIndex B = 7 := by
  let V := B ⊔ A.normalCore
  have hh : ¬7 ∣ V.index := fun h => hb (Mark.of_image hG ha h5 h)
  have hd : 7 ∣ A.relIndex V := by
    have hu := index_dvd_of_le (inf_le_left : A ⊓ V ≤ A)
    rw [ha,index_inf] at hu
    exact ((by decide : Nat.Prime 7).dvd_mul.mp hu).resolve_right hh
  have hi : A.relIndex V = A.relIndex B := by
    let π := QuotientGroup.mk' A.normalCore
    have hk : π.ker = A.normalCore := QuotientGroup.ker_mk' _
    have hl := relIndex_map_map π A B
    rw [hk,sup_of_le_left A.normalCore_le] at hl
    have hu := relIndex_comap (A.map π) π B
    rw [comap_map_eq,hk,sup_of_le_left A.normalCore_le] at hu
    exact hl.symm.trans hu.symm
  rw [hi] at hd
  have hu := relIndex_le_of_le_right (H := A) (show B ≤ ⊤ from le_top)
    (by rw [relIndex_top_right];exact index_ne_zero_of_finite)
  rw [relIndex_top_right,ha] at hu
  exact le_antisymm hu (Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) hd)

end HerzogSchonheim
