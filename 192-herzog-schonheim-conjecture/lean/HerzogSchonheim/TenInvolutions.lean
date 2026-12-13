module

public import HerzogSchonheim.TripleAvoid
public import HerzogSchonheim.OneLetter

/-! # Every involution in the ten-point image fixes exactly two letters -/

public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Equiv Perm Finset
open scoped Classical Pointwise
variable {X : Type*} [Fintype X] [DecidableEq X] {M : Subgroup (Perm X)} [IsPreprimitive M X]

theorem ten_not_three (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M)) (a : M) :
    ¬IsThreeCycle a.val := by
  intro h
  have he := alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (inferInstance : IsPreprimitive M X) h a.property
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have := hs 7 (by decide)
    (dvd_trans (by rw [nat_card_alternatingGroup,hc];decide) (card_dvd_of_le he))
  omega

theorem ten_not_four (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (ht : IsMultiplyPretransitive M X 2) (t : M) (ho : t*t = 1) : t.val.support.card ≠ 4 := by
  intro h4
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < t.val.support.card)
  let A := stabilizer M x
  let S := t.val.support.erase x
  have hs' : S.card = 3 := by rw [show S = _ from rfl,card_erase_of_mem hx,h4]
  have hu (z : X) (hz : z ∈ S) : (orbit A z).ncard = 9 := by
    have hzx : z ≠ x := (mem_erase.mp hz).1
    have he : orbit A z = ({x}ᶜ : Set X) := by
      ext w
      constructor
      · rintro ⟨g,rfl⟩ e
        exact hzx (MulAction.injective g.val ((show g.val • z = x from e).trans
          (mem_stabilizer_iff.mp g.property).symm))
      intro hw
      obtain ⟨g,hg,hg'⟩ := (is_two_pretransitive_iff.mp ht) hzx.symm (Ne.symm (show w ≠ x from hw))
      exact ⟨⟨g,mem_stabilizer_iff.mpr hg⟩,hg'⟩
    rw [he,Set.ncard_compl,hc,Set.ncard_singleton]
  obtain ⟨u,hu⟩ := avoid_three S hs' hu
  let b := u.val*t*u.val⁻¹
  have hb : b*b = 1 := by
    change (MulAut.conj u.val t)*(MulAut.conj u.val t)=1
    rw [← map_mul,ho,map_one]
  have he : (t.val.support ∩ b.val.support).card = 1 := by
    change (t.val.support ∩ (u.val.val*t.val*u.val.val⁻¹).support).card = 1
    rw [support_conj,Finset.card_eq_one]
    refine ⟨x,?_⟩
    have hux : u.val.val x = x := mem_stabilizer_iff.mp u.property
    ext y
    rw [mem_inter,Finset.mem_map,Finset.mem_singleton]
    constructor
    · rintro ⟨hy,z,hz,rfl⟩
      change u.val.val z = x
      by_contra hn
      have hzx : z ≠ x := fun e => hn (e ▸ hux)
      exact hu z (mem_erase.mpr ⟨hzx,hz⟩) (mem_erase.mpr ⟨hn,hy⟩)
    intro h
    subst y
    exact ⟨hx,x,hx,hux⟩
  exact ten_not_three hc hs (t*b*t*b) (single_commutator _ _ (congrArg Subtype.val ho)
    (congrArg Subtype.val hb) he)

theorem ten_involution (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) (t : M) (ho : orderOf t = 2) :
    t.val.support.card = 8 := by
  have he : sign t.val = 1 := even_image (fun V h => (by decide : 7 ≤ 8).trans (hG V h)) M.subtype t
  have hf : t^2 = 1 := by rw [← ho,pow_orderOf_eq_one]
  have hf' : t.val^2 = 1 := congrArg Subtype.val hf
  have h4 := ten_not_four hc hs (ten_two hc hs hG) t (by rwa [← sq])
  rw [sign_of_pow_two_eq_one hf',t.val.card_fixedPoints,Nat.sub_sub_self t.val.sum_cycleType_le,
    sum_cycleType] at he
  have h2 : 2 ∣ t.val.support.card := by
    rw [← sum_cycleType,cycleType_of_pow_prime_eq_one hf',Multiset.sum_replicate,nsmul_eq_mul]
    exact dvd_mul_left _ _
  have hu := t.val.support.card_le_univ
  rw [← Nat.card_eq_fintype_card,hc] at hu
  have h0 : t.val.support.card ≠ 0 := by
    intro ht
    have : t = 1 := Subtype.ext (support_eq_empty_iff.mp (card_eq_zero.mp ht))
    rw [this,orderOf_one] at ho
    contradiction
  exact (by decide : ∀ m ∈ Icc 1 10, m ≠ 4 → 2 ∣ m → (-1:ℤˣ)^(m/2) = 1 → m = 8)
    _ (mem_Icc.mpr (by omega)) h4 h2 he

end HerzogSchonheim.Exponents
