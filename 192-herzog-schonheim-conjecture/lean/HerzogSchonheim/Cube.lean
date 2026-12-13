module

public import HerzogSchonheim.SevenNormalizer
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin

/-! # The binary affine group has index fifteen in the alternating group on eight letters -/

@[expose] public section
namespace HerzogSchonheim.Cube
open Equiv Perm Subgroup Finset
open scoped Classical
abbrev V := Fin 3 → ZMod 2
abbrev L := V ≃ₗ[ZMod 2] V
abbrev A := V ≃ᵃ[ZMod 2] V

theorem points : Nat.card V = 8 := by
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]
  decide

theorem linear_size : Nat.card L = 168 := by
  let e : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) ≃* L :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  refine (Nat.card_congr e.toEquiv).symm.trans ?_
  refine (Matrix.card_GL_field (𝔽 := ZMod 2) 3).trans ?_
  rw [ZMod.card]
  decide +kernel

noncomputable def pairs : A ≃ V × L where
  toFun f := (f 0,f.linear)
  invFun z := AffineEquiv.ofLinearEquiv z.2 (0 : V) z.1
  left_inv f := by
    ext x : 1
    simp only [AffineEquiv.ofLinearEquiv_apply,vsub_eq_sub,sub_zero,vadd_eq_add]
    simpa only [vadd_eq_add,add_zero] using (f.map_vadd (0 : V) x).symm
  right_inv z := by
    simp [AffineEquiv.ofLinearEquiv_apply,AffineEquiv.linear_ofLinearEquiv]

theorem affine_size : Nat.card A = 1344 := by
  rw [Nat.card_congr pairs,Nat.card_prod,points,linear_size]

def action : A →* Perm V where
  toFun f := f.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

theorem action_inj : Function.Injective action := AffineEquiv.toEquiv_injective

theorem size_image : Nat.card action.range = 1344 :=
  (Nat.card_congr (MonoidHom.ofInjective action_inj).toEquiv).symm.trans affine_size

private theorem not_half (M : Subgroup (Perm V)) (hm : M ≤ alternatingGroup V)
    (hc : Nat.card M = 672) : False := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 7 M := Classical.arbitrary _
  let T := normalizer ((P : Subgroup M) : Set M)
  have he : ¬2 ∣ Nat.card T :=
    seven_normalizer (X := V) (U := univ) (by rw [points];decide)
      (by rw [card_univ,← Nat.card_eq_fintype_card,points])
      M (fun t ht => ⟨subset_univ _,mem_alternatingGroup.mp (hm ht)⟩) (by rw [hc];decide) P
  have hi : T.index ≡ 1 [MOD 7] := by
    rw [← show Nat.card (Sylow 7 M) = T.index from P.card_eq_index_normalizer]
    exact card_sylow_modEq_one _ _
  have hh : T.index * Nat.card T = 672 := T.index_mul_card.trans hc
  have hl : 7 ∣ Nat.card T :=
    ((show 7 ∣ Nat.card P by rw [P.card_eq_multiplicity,hc];decide +kernel)).trans <|
      card_dvd_of_le (le_normalizer : (P : Subgroup M) ≤ T)
  have ht : T.index ∣ 96 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7)
    ((Nat.mul_dvd_mul hl (dvd_refl T.index)).trans ((dvd_of_eq T.card_mul_index).trans (dvd_of_eq hc)))
  have hu : 32 ∣ T.index := ((Nat.prime_two.coprime_iff_not_dvd.mpr he).pow_left 5).dvd_of_dvd_mul_right
    (by rw [hh];decide)
  exact (by decide +kernel : ∀ i ∈ Icc 1 96, i ∣ 96 → 32 ∣ i → ¬i ≡ 1 [MOD 7])
    T.index (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos ht (by decide),Nat.le_of_dvd (by decide) ht⟩) ht hu hi

theorem even : action.range ≤ alternatingGroup V := by
  apply relIndex_eq_one.mp
  have hd := relIndex_dvd_index_of_normal (alternatingGroup V) action.range
  rw [alternatingGroup.index_eq_two] at hd
  refine (Nat.prime_two.eq_one_or_self_of_dvd _ hd).resolve_right fun he => ?_
  have hi := relIndex_mul_card (alternatingGroup V) action.range
  rw [he,size_image] at hi
  exact not_half (alternatingGroup V ⊓ action.range) inf_le_left (by omega)

noncomputable def rotations := action.codRestrict (alternatingGroup V)
  (fun f => even (show action f ∈ action.range from ⟨_,rfl⟩))

theorem rotations_inj : Function.Injective rotations :=
  fun _ _ he => action_inj (congrArg Subtype.val he)

theorem index_fifteen : rotations.range.index = 15 := by
  have hc : Nat.card rotations.range = 1344 :=
    (Nat.card_congr (MonoidHom.ofInjective rotations_inj).toEquiv).symm.trans affine_size
  have hi := rotations.range.index_mul_card
  rw [hc,nat_card_alternatingGroup,points,show Nat.factorial 8 = 40320 by decide] at hi
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 1344) (hi.trans (by decide : 40320 / 2 = 15 * 1344))

end HerzogSchonheim.Cube

