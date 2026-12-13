module

public import HerzogSchonheim.SevenImage
public import HerzogSchonheim.HalfBlocks
import all HerzogSchonheim.Contact360
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-! # In a seven-point image missing five, any subgroup intransitive on the points
lies in a subgroup of index seven. -/

public section
namespace HerzogSchonheim
open MulAction Equiv Perm Subgroup
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X] (M : Subgroup (Perm X)) [IsPreprimitive M X]
    (hx : Nat.card X = 7) (h5 : ¬5 ∣ Nat.card M)
    (hmin : ∀ U : Subgroup M, U ≠ ⊤ → 7 ≤ U.index)

include hx h5 in
private theorem normal_three_fixed (J : Subgroup M) (P : Subgroup J) [P.Normal]
    (hc : Nat.card P = 3) : (fixedPoints J X).Nonempty := by
  have hp : IsPGroup 3 P := IsPGroup.of_card (n := 1) (by rw [hc,pow_one])
  obtain ⟨x,hx'⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card X (by rw [hx];decide)
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' 3 (G := P) (by rw [hc])
  have ho : orderOf t.val.val = 3 := by rw [orderOf_coe,orderOf_coe,ht]
  exact ⟨x,fun g => seven_unique M hx h5 ho (smul_mem_fixedPoints_of_normal g hx' t) (hx' t)⟩

include hx h5 in
private theorem no_index_two (J : Subgroup M) (hj : Nat.card J = 12)
    (h : ¬(fixedPoints J X).Nonempty) (Y : Subgroup J) : Y.index ≠ 2 := by
  intro hi
  have hn := normal_of_index_eq_two hi
  have hy := Y.index_mul_card
  rw [hi,hj] at hy
  have he : Nat.card Y = 6 := by omega
  let P : Sylow 3 Y := Classical.arbitrary _
  have hp : Nat.card P = 3 := by rw [P.card_eq_multiplicity,he];decide +kernel
  have hu := (P : Subgroup Y).index_mul_card
  rw [he,hp] at hu
  have hc : (P : Subgroup Y).Characteristic :=
    P.characteristic_of_normal (normal_of_index_eq_two (by omega))
  let Q := (P : Subgroup Y).map Y.subtype
  have hq : Q.Normal := by unfold Q;infer_instance
  exact h (normal_three_fixed M hx h5 J Q
    ((Nat.card_congr ((P : Subgroup Y).equivMapOfInjective Y.subtype
      Y.subtype_injective).toEquiv).symm.trans hp))

include hx h5 hmin in
private theorem twelve_over (J : Subgroup M) (hj : Nat.card J = 12) (hi : J.index = 14)
    (h : ¬(fixedPoints J X).Nonempty) : ∃ U : Subgroup M, J ≤ U ∧ U.index = 7 := by
  have hm := J.index_mul_card
  rw [hj,hi] at hm
  let P : Sylow 2 J := Classical.arbitrary _
  have hp : Nat.card P = 4 := by rw [P.card_eq_multiplicity,hj];decide +kernel
  have hu := (P : Subgroup J).index_mul_card
  rw [hp,hj] at hu
  have hn : (P : Subgroup J).Normal :=
    Exponents.normal_three (no_index_two M hx h5 J hj h) _ (by omega)
  let Q := (P : Subgroup J).map J.subtype
  let U := normalizer (Q : Set M)
  have hq : Nat.card Q = 4 :=
    (Nat.card_congr ((P : Subgroup J).equivMapOfInjective J.subtype J.subtype_injective).toEquiv).symm.trans hp
  have hu' : J ≤ U := by
    apply le_normalizer_iff.mpr
    rintro a ha _ ⟨x,hx,rfl⟩
    exact ⟨_,hn.conj_mem x hx (⟨a,ha⟩ : J),rfl⟩
  have hg : IsPGroup 2 Q := P.isPGroup'.map _
  have hne : U ≠ ⊤ := by
    intro ht
    have hQ : Q.Normal := normalizer_eq_top_iff.mp ht
    obtain ⟨x,hf⟩ := hg.nonempty_fixed_point_of_prime_not_dvd_card X (by rw [hx];decide)
    have hh : Q = ⊥ := by
      refine eq_bot_iff.mpr fun t ht => ?_
      apply Subtype.ext
      apply Equiv.ext
      intro y
      obtain ⟨g,rfl⟩ := exists_smul_eq M x y
      exact smul_mem_fixedPoints_of_normal g hf (⟨t,ht⟩ : Q)
    rw [hh,card_bot] at hq
    omega
  obtain ⟨R,hR⟩ := hg.exists_le_sylow
  have hr : Nat.card R = 8 := by rw [R.card_eq_multiplicity,← hm];decide +kernel
  have hi' := relIndex_mul_card Q (R : Subgroup M)
  rw [inf_eq_left.mpr hR,hq,hr] at hi'
  have hl : (R : Subgroup M) ≤ U :=
    (normal_subgroupOf_iff_le_normalizer hR).mp (normal_of_index_eq_two
      (show Q.relIndex (R : Subgroup M) = 2 by omega))
  have hd := card_dvd_of_le hl
  rw [hr] at hd
  have hu2 := card_dvd_of_le hu'
  rw [hj] at hu2
  have hab := U.index_mul_card
  have hle := hmin U hne
  have hpos : 0 < Nat.card U := Nat.card_pos
  have hc : 24 ≤ Nat.card U := by omega
  have := Nat.mul_le_mul_left U.index hc
  rw [hab] at this
  exact ⟨U,hu',by omega⟩

include hx h5 hmin in
theorem seven_over (J : Subgroup M) (h7 : 7 ∣ J.index) :
    ∃ U : Subgroup M, J ≤ U ∧ U.index = 7 := by
  by_cases hf : (fixedPoints J X).Nonempty
  · obtain ⟨x,hx'⟩ := hf
    exact ⟨stabilizer M x,fun g hg => mem_stabilizer_iff.mpr (hx' ⟨g,hg⟩),
      (index_stabilizer_of_transitive M x).trans hx⟩
  have hd := seven_image_card M hx h5 hmin
  have hc : Nat.card J ∣ 24 := by
    have hu := (Nat.mul_dvd_mul h7 (dvd_refl (Nat.card J)))
    rw [J.index_mul_card] at hu
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7) (hu.trans hd)
  have he : Nat.card J ∣ 2^3 ∨ Nat.card J = 3 ∨ Nat.card J = 6 ∨ Nat.card J = 12 ∨
      Nat.card J = 24 := by
    exact (by decide : ∀ k ∈ Finset.range 25, k ∣ 24 → k ∣ 2^3 ∨ k = 3 ∨ k = 6 ∨ k = 12 ∨ k = 24)
      _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hc))) hc
  rcases he with he | he | he | he | he
  · exact False.elim (hf ((IsPGroup.of_card_dvd_pow he).nonempty_fixed_point_of_prime_not_dvd_card
      X (by rw [hx];decide)))
  · exact False.elim (hf ((IsPGroup.of_card (p := 3) (n := 1) (G := J) (by rw [he];decide)
      ).nonempty_fixed_point_of_prime_not_dvd_card X (by rw [hx];decide)))
  · let P : Sylow 3 J := Classical.arbitrary _
    have hp : Nat.card P = 3 := by rw [P.card_eq_multiplicity,he];decide +kernel
    have hu := (P : Subgroup J).index_mul_card
    rw [hp,he] at hu
    have hn : (P : Subgroup J).Normal := normal_of_index_eq_two (by omega)
    exact False.elim (hf (normal_three_fixed M hx h5 J P hp))
  · have hh := Nat.le_of_dvd (by decide) hd
    have hu := J.index_mul_card
    rw [he] at hu
    have hp : 0 < J.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
    by_cases h : J.index = 7
    · exact ⟨J,le_rfl,h⟩
    exact twelve_over M hx h5 hmin J he (by omega) hf
  have hh := Nat.le_of_dvd (by decide) hd
  have hu := J.index_mul_card
  rw [he] at hu
  have hp : 0 < J.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
  exact ⟨J,le_rfl,by omega⟩

end HerzogSchonheim
