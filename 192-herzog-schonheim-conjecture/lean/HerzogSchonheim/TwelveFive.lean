module

public import HerzogSchonheim.TwelveComplement
import Mathlib.GroupTheory.Transfer

/-! # A double five-cycle from the action on a Sylow eleven subgroup -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Equiv Perm
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X] {M : Subgroup (Perm X)} [IsPretransitive M X]

theorem twelve_five (hc : Nat.card X = 12) (h11 : 11 ∣ Nat.card M)
    (hm : ∀ t : M, sign t.val = 1) :
    ∃ t : M, orderOf t = 5 ∧ 10 ≤ t.val.support.card := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P := Classical.arbitrary (Sylow 11 M)
  let N := normalizer (P : Set M)
  let C := centralizer (P : Set M)
  have hc' : Nat.card P = 11 := by
    have hh := (P : Subgroup M).card_subgroup_dvd_card.trans M.card_subgroup_dvd_card
    rw [Nat.card_perm,hc] at hh
    have hd := ((by decide : Nat.Prime 11).dvd_mul.mp (show 11 ∣ (P : Subgroup M).index *
      Nat.card P by rwa [index_mul_card])).resolve_left P.not_dvd_index
    obtain ⟨k,hk⟩ := P.isPGroup'.exists_card_eq
    rcases k with _|_|k
    · rw [hk,pow_zero] at hd
      contradiction
    · exact hk
    exact False.elim ((by decide : ¬11^2 ∣ Nat.factorial 12)
      ((pow_dvd_pow _ (show 2 ≤ k+2 by omega)).trans (hk ▸ hh)))
  have hn : ¬2 ∣ Nat.card N := by
    intro hd
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' 2 hd
    obtain ⟨hl,hh⟩ := eleven_normalizer hc P hc' u (by intro h;rw [h,orderOf_one] at hu;contradiction)
    let t := u.val.val
    have he : sign t = 1 := hm u.val
    have ho : t^2 = 1 := by rw [show t = _ from rfl,← hu,← orderOf_coe,← orderOf_coe,pow_orderOf_eq_one]
    rw [sign_of_pow_two_eq_one ho,t.card_fixedPoints,Nat.sub_sub_self t.sum_cycleType_le,
      sum_cycleType] at he
    have h2 : 2 ∣ t.support.card := by
      rw [← sum_cycleType,cycleType_of_pow_prime_eq_one ho,Multiset.sum_replicate,nsmul_eq_mul]
      exact dvd_mul_left _ _
    change 10 ≤ t.support.card at hl
    change t.support.card ≤ 11 at hh
    rw [show t.support.card = 10 by omega] at he
    exact (by decide : (-1:ℤˣ)^(10/2:ℕ) ≠ 1) he
  have hv : 5 ∣ Nat.card N := by
    by_contra hv
    have hP : IsCyclic P := isCyclic_of_prime_card (p := 11) hc'
    have key := card_dvd_of_injective _ (QuotientGroup.kerLift_injective (P : Subgroup M).normalizerMonoidHom)
    rw [normalizerMonoidHom_ker, ← index, ← relIndex, hP.card_mulAut, hc', Nat.totient_prime Fact.out] at key
    have hl : C.relIndex N = 1 := Nat.eq_one_of_dvd_coprimes
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hn).mul_left
        ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hv)) key (relIndex_dvd_card _ _)
    have hle : N ≤ C := relIndex_eq_one.mp hl
    exact no_eleven_quotient hc (MonoidHom.transferSylow P hle).ker
      ((MonoidHom.ker_transferSylow_isComplement' P hle).symm.index_eq_card.trans hc')
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' 5 hv
  exact ⟨u.val,(orderOf_coe u).trans hu,(eleven_normalizer hc P hc' u (by
    intro h;rw [h,orderOf_one] at hu;contradiction)).1⟩

end HerzogSchonheim

