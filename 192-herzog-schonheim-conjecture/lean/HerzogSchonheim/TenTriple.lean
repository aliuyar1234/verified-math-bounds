module

public import HerzogSchonheim.TenLimits

/-! # The four letters fixed by a three-element in order 2160 -/

public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Equiv Perm Finset
open scoped Classical Pointwise
variable {X : Type*} [Fintype X] [DecidableEq X] {M : Subgroup (Perm X)} [IsPreprimitive M X]

theorem ten_large_orbit (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) (hm : Nat.card M = 2160)
    {s : Set X} (h : s.ncard = 2) {x : X} (hx : x ∉ s) :
    orbit (fixingSubgroup M s) x = sᶜ ∧ Nat.card (fixingSubgroup M (insert x s)) = 3 := by
  let B := fixingSubgroup M s
  have hb : Nat.card B = 24 := by have := ten_pair hc hs hG h;unfold B;omega
  obtain ⟨hl,hu⟩ := ten_orbit hc hs hG h hx
  let D := stabilizer B x
  have hd : D.index * Nat.card D = 24 := D.index_mul_card.trans hb
  have he : D.index = 8 := by
    have hg : Nat.Coprime 8 (Nat.card D) := (Nat.prime_two.coprime_iff_not_dvd.mpr hu).pow_left 3
    have h8 : 8 ∣ D.index := hg.dvd_of_dvd_mul_right (by rw [hd];decide)
    have ht := Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) h8
    exact le_antisymm ((index_stabilizer B x).trans_le hl) ht
  constructor
  · refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨g,rfl⟩ he'
      have hh : g.val • x = x := MulAction.injective g.val ((mem_fixingSubgroup_iff M).mp g.property _ he')
      exact hx (hh ▸ (show g.val • x ∈ s from he'))
    rw [Set.ncard_compl,hc,h,← index_stabilizer]
    exact he.ge
  have hi : fixingSubgroup M (insert x s) = stabilizer M x ⊓ B := by
    ext g
    simp [B,mem_fixingSubgroup_iff,mem_stabilizer_iff]
  have hh := (stabilizer M x).relIndex_mul_card B
  rw [relIndex,stabilizer_subgroupOf,hb,← hi,show (stabilizer B x).index = 8 from he] at hh
  omega

theorem ten_four (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) (hm : Nat.card M = 2160) :
    ∃ t : M, orderOf t = 3 ∧ (fixedBy X t).ncard = 4 := by
  let e := (Finite.equivFinOfCardEq hc).symm
  let s : Set X := {e 0,e 1}
  have hh : s.ncard = 2 := Set.ncard_pair (e.injective.ne (by decide))
  have hn : e 2 ∉ s := by simp [s]
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' 3
    (dvd_of_eq (ten_large_orbit hc hs hG hm hh hn).2.symm)
  let t := u.val
  have ht : orderOf t = 3 := by rw [show t = _ from rfl,orderOf_coe,hu]
  refine ⟨t,ht,?_⟩
  have hf : insert (e 2) s ⊆ fixedBy X t := fun y hy => (mem_fixingSubgroup_iff M).mp u.property _ hy
  have hl := Set.ncard_le_ncard hf
  rw [Set.ncard_insert_of_notMem hn,hh] at hl
  have he : fixedBy X t = (↑t.val.support : Set X)ᶜ := by
    ext x
    change t.val x = x ↔ _
    simp [mem_support]
  rw [he,Set.ncard_compl,Set.ncard_coe_finset,hc] at hl ⊢
  have hd : 3 ∣ t.val.support.card := by
    have hp : t.val^3 = 1 := by rw [← show orderOf t.val = 3 by rw [orderOf_coe,ht],pow_orderOf_eq_one]
    rw [← sum_cycleType,cycleType_of_pow_prime_eq_one hp,Multiset.sum_replicate,nsmul_eq_mul]
    exact dvd_mul_left _ _
  have hn : t.val.support.card ≠ 3 := fun h => ten_not_three hc hs t (card_support_eq_three_iff.mp h)
  have hn' : t.val.support.card ≠ 0 := by
    intro h
    have : t = 1 := Subtype.ext (support_eq_empty_iff.mp (card_eq_zero.mp h))
    rw [this,orderOf_one] at ht
    contradiction
  omega

end HerzogSchonheim.Exponents

