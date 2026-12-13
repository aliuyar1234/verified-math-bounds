module

public import HerzogSchonheim.NearDegree
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # A degree-eight image without seven cannot have a full Sylow subgroup at three -/

public section
namespace HerzogSchonheim
open MulAction Equiv Perm Subgroup
open scoped Classical
variable {G X : Type*} [Group G] [Finite G] [Fintype X]

private theorem triple_in [DecidableEq X] (M : Subgroup (Perm X)) (hx : Nat.card X = 8)
    (h9 : 9 ∣ Nat.card M) : ∃ t ∈ M, IsThreeCycle t := by
  let e := (Finite.equivFinOfCardEq hx).symm
  let t : Perm X := swap (e 0) (e 1) * swap (e 0) (e 2)
  have ht : IsThreeCycle t := isThreeCycle_swap_mul_swap_same (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
  have hp : IsPGroup 3 (zpowers t) := IsPGroup.of_card
    (n := 1) (by rw [Nat.card_zpowers,ht.orderOf,pow_one])
  have hi : ¬3 ∣ M.index := by
    intro hd
    have hh := Nat.mul_dvd_mul hd h9
    rw [M.index_mul_card,Nat.card_perm,hx] at hh
    exact (by decide : ¬3*9 ∣ Nat.factorial 8) hh
  obtain ⟨x,hx⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card (Perm X ⧸ M) hi
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  have he : (QuotientGroup.mk (t*g) : Perm X ⧸ M) = QuotientGroup.mk g :=
    hx (⟨t,mem_zpowers t⟩ : zpowers t)
  refine ⟨g⁻¹*t*g,?_,?_⟩
  · rw [mul_assoc]
    exact QuotientGroup.eq.mp he.symm
  rw [IsThreeCycle,show g⁻¹*t*g = g⁻¹*t*(g⁻¹)⁻¹ by rw [inv_inv],cycleType_conj]
  exact ht

theorem eight_image_not_nine (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    {A : Subgroup G} (ha : A.index = 8) (h7 : ¬7 ∣ A.normalCore.index) : ¬9 ∣ A.normalCore.index := by
  let X := G ⧸ A
  let := Fintype.ofFinite X
  let := Classical.typeDecidableEq X
  have hc : Nat.card X = 8 := ha
  have hn : A ≠ ⊤ := by intro h;rw [h,index_top] at ha;omega
  have hpr : IsPreprimitive G X := primitive_of_min (by decide : Nat.Prime 7) hG hn (by omega)
  let f := toPermHom G X
  let e : MulActionHom (⇑f.rangeRestrict) X X := ⟨id,fun _ _ => rfl⟩
  have hpr' : IsPreprimitive f.range X := IsPreprimitive.of_surjective (f := e) Function.surjective_id
  have he : A.normalCore.index = Nat.card f.range := by rw [normalCore_eq_ker,index_ker]
  intro hd
  rw [he] at hd
  obtain ⟨t,ht,ht'⟩ := triple_in f.range hc hd
  have hs := alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hpr' ht' ht
  apply h7
  rw [he]
  refine dvd_trans ?_ (card_dvd_of_le hs)
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rw [nat_card_alternatingGroup,hc]
  decide

theorem eight_not_nine (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    {A : Subgroup G} (ha : A.index = 8) (h7 : ¬7 ∣ Nat.card G) : ¬9 ∣ A.normalCore.index :=
  eight_image_not_nine hG ha (fun h => h7 (h.trans A.normalCore.index_dvd_card))

end HerzogSchonheim
