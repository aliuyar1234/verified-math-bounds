module

public import HerzogSchonheim.NearDegree
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Small permutation images in degree seven -/

public section
namespace HerzogSchonheim
open MulAction Equiv Perm Subgroup
open scoped Classical
variable {G X : Type*} [Group G] [Finite G] [Fintype X]

private theorem seven_triple [DecidableEq X] (M : Subgroup (Perm X)) (hx : Nat.card X = 7)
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
    exact (by decide : ¬3*9 ∣ Nat.factorial 7) hh
  obtain ⟨x,hx⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card (Perm X ⧸ M) hi
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  have he : (QuotientGroup.mk (t*g) : Perm X ⧸ M) = QuotientGroup.mk g :=
    hx (⟨t,mem_zpowers t⟩ : zpowers t)
  refine ⟨g⁻¹*t*g,?_,?_⟩
  · rw [mul_assoc]
    exact QuotientGroup.eq.mp he.symm
  rw [IsThreeCycle,show g⁻¹*t*g = g⁻¹*t*(g⁻¹)⁻¹ by rw [inv_inv],cycleType_conj]
  exact ht


private theorem no_triple [DecidableEq X] (M : Subgroup (Perm X)) [IsPreprimitive M X]
    (hx : Nat.card X = 7) (h5 : ¬5 ∣ Nat.card M) {t : Perm X} (ht : t ∈ M) :
    ¬IsThreeCycle t := by
  intro h
  have hs := alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (inferInstance : IsPreprimitive M X) h ht
  apply h5
  refine dvd_trans ?_ (card_dvd_of_le hs)
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rw [nat_card_alternatingGroup,hx]
  decide

theorem seven_image_card [DecidableEq X] (M : Subgroup (Perm X)) [IsPreprimitive M X]
    (hx : Nat.card X = 7) (h5 : ¬5 ∣ Nat.card M)
    (hmin : ∀ U : Subgroup M, U ≠ ⊤ → 7 ≤ U.index) : Nat.card M ∣ 168 := by
  have hn : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have h9 : ¬9 ∣ Nat.card M := by
    intro hd
    obtain ⟨t,ht,ht'⟩ := seven_triple M hx hd
    exact no_triple M hx h5 ht ht'
  have he : M ≤ alternatingGroup X := by
    apply relIndex_eq_one.mp
    have hu := relIndex_dvd_index_of_normal (alternatingGroup X) M
    rw [alternatingGroup.index_eq_two] at hu
    by_contra hb
    have ht : (alternatingGroup X).subgroupOf M ≠ ⊤ := fun e => hb (index_eq_one.mpr e)
    have hl : 7 ≤ (alternatingGroup X).relIndex M := hmin _ ht
    have := Nat.le_of_dvd (by decide) hu
    omega
  have hh := card_dvd_of_le he
  rw [nat_card_alternatingGroup,hx] at hh
  have hs : Nat.card M ∣ 504 :=
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm.dvd_of_dvd_mul_left hh
  have test : ∀ k ∈ Finset.range 505, k ∣ 504 → ¬9 ∣ k → k ∣ 168 := by decide +kernel
  exact test _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hs))) hs h9

theorem seven_unique [DecidableEq X] (M : Subgroup (Perm X)) [IsPreprimitive M X]
    (hx : Nat.card X = 7) (h5 : ¬5 ∣ Nat.card M) {t : M} (ht : orderOf t = 3)
    {x y : X} (hx' : t • x = x) (hy' : t • y = y) : x = y := by
  by_contra hn
  let f : Perm X := t.val
  have ho : orderOf f = 3 := (Subgroup.orderOf_coe t).trans ht
  have hs : ({x,y} : Finset X) ⊆ f.supportᶜ := by
    have h1 : f x = x := hx'
    have h2 : f y = y := hy'
    simp [Finset.insert_subset_iff,mem_support,h1,h2]
  have hc := Finset.card_le_card hs
  rw [Finset.card_pair hn,Finset.card_compl,← Nat.card_eq_fintype_card,hx] at hc
  have hcy := isCycle_of_prime_order (σ := f) (by rw [ho];decide) (by omega)
  exact no_triple M hx h5 t.property (card_support_eq_three_iff.mp
    (hcy.orderOf.symm.trans ho))

end HerzogSchonheim
