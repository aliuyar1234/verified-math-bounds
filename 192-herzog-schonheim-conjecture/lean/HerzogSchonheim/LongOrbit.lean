module

public import HerzogSchonheim.PrimeKernel
public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-! # A transitive action on fewer than twice the prime number of letters -/

public section
namespace HerzogSchonheim
open MulAction SubMulAction
open scoped Pointwise

variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] {p : ℕ}

omit [Finite G] in
theorem moving_orbit (hp : p.Prime) (P : Subgroup G) (hg : IsPGroup p P)
    (x : X) (hx : x ∉ fixedPoints P X) (hm : Nat.card X < 2*p) :
    (orbit P x).ncard = p := by
  let : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite (orbit P x)
  have he := mt mem_fixedPoints_iff_card_orbit_eq_one.mpr hx
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at he
  obtain ⟨k,hk⟩ := hg.card_orbit x
  rw [Nat.card_coe_set_eq] at hk
  have hu := (Set.ncard_le_card (orbit P x)).trans_lt hm
  rcases k with _ | _ | k
  · simp [hk] at he
  · simpa using hk
  have hl : 2 ≤ p ^ (k+1) := hp.two_le.trans
    (Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self _ (by omega)))
  rw [hk,pow_succ] at hu
  exact (hu.not_ge (Nat.mul_le_mul_right _ hl)).elim

omit [Finite G] in
theorem long_fixed (hp : p.Prime) (P : Subgroup G) (hg : IsPGroup p P)
    (x : X) (hx : x ∉ fixedPoints P X) (hm : Nat.card X < 2*p) :
    P ≤ fixingSubgroup G (orbit P x)ᶜ := by
  intro g h
  apply (mem_fixingSubgroup_iff G).mpr
  intro y hy
  have hy' : y ∈ fixedPoints P X := by
    by_contra hb
    have hd : Disjoint (orbit P x) (orbit P y) := Set.disjoint_left.mpr
      fun _ h h' => hy (mem_orbit_trans (mem_orbit_symm.mp h') h)
    have hu := Set.ncard_le_card (orbit P x ∪ orbit P y)
    rw [Set.ncard_union_eq hd,moving_orbit hp P hg x hx hm,moving_orbit hp P hg y hb hm] at hu
    omega
  exact hy' (⟨g,h⟩ : P)

omit [Finite G] in
theorem long_transitive (hp : p.Prime) (hG : IsPreprimitive G X)
    (P : Subgroup G) (hg : IsPGroup p P) (x : X) (hx : x ∉ fixedPoints P X)
    (hl : p < Nat.card X) (hm : Nat.card X < 2*p) :
    IsMultiplyPretransitive G X (Nat.card X - p + 1) := by
  let s := (orbit P x)ᶜ
  have he := moving_orbit hp P hg x hx hm
  have hs : s.ncard = Nat.card X - p := by rw [show s = _ from rfl,Set.ncard_compl,he]
  have hi := long_fixed hp P hg x hx hm
  have ht : IsPretransitive (fixingSubgroup G s) (ofFixingSubgroup G s) := by
    constructor
    intro a b
    have ha : a.val ∈ orbit P x := not_not.mp a.property
    have hb : b.val ∈ orbit P x := not_not.mp b.property
    obtain ⟨g,hg⟩ := mem_orbit_trans hb (mem_orbit_symm.mp ha)
    exact ⟨⟨g.val,hi g.property⟩,Subtype.ext hg⟩
  have hc : Nat.card (ofFixingSubgroup G s) = p := by
    rw [show Nat.card (ofFixingSubgroup G s) = sᶜ.ncard from Nat.card_coe_set_eq _,
      Set.ncard_compl,hs]
    omega
  have hh : IsPreprimitive (fixingSubgroup G s) (ofFixingSubgroup G s) :=
    IsPreprimitive.of_prime_card (hc.symm ▸ hp)
  have hp2 := hp.two_le
  obtain ⟨n,hn⟩ : ∃ n, Nat.card X - p = n+1 := ⟨Nat.card X - p - 1,by omega⟩
  have ht' := hG.isMultiplyPreprimitive (hs.trans hn) (by omega) hh
  rw [hn]
  exact IsMultiplyPreprimitive.isMultiplyPretransitive G X (n+2)

variable {A B : Subgroup G}

theorem moving_subgroup (hp : p.Prime) (ha : p ∣ A.normalCore.index)
    (hb : ¬p ∣ B.index) :
    ∃ P : Subgroup G, P ≤ B ∧ IsPGroup p P ∧ ∃ x : G ⧸ A, x ∉ fixedPoints P (G ⧸ A) := by
  let : Fact p.Prime := ⟨hp⟩
  let Q : Sylow p B := Classical.arbitrary _
  let P := (Q : Subgroup B).map B.subtype
  have hn : ¬p ∣ P.index := by
    rw [show P = _ from rfl,Subgroup.index_map_subtype]
    exact hp.not_dvd_mul Q.not_dvd_index hb
  refine ⟨P,Subgroup.map_subtype_le _,Q.isPGroup'.map _,?_⟩
  by_contra! h
  have he : P ≤ A.normalCore := by
    rw [A.normalCore_eq_ker]
    intro g hg
    apply MonoidHom.mem_ker.mpr
    ext x
    exact h x (⟨g,hg⟩ : P)
  exact hn (ha.trans (Subgroup.index_dvd_of_le he))

theorem primitive_of_min (hp : p.Prime) (hG : ∀ U : Subgroup G, U ≠ ⊤ → p ≤ U.index)
    (ha : A ≠ ⊤) (hm : A.index < 2*p) : IsPreprimitive G (G ⧸ A) := by
  have hcard : 1 < Nat.card (G ⧸ A) := hp.one_lt.trans_le (hG _ ha)
  have : Nontrivial (G ⧸ A) := Finite.one_lt_card_iff_nontrivial.mp hcard
  rw [← isCoatom_stabilizer_iff_preprimitive G (QuotientGroup.mk (1:G) : G ⧸ A),
    stabilizer_quotient]
  refine ⟨ha,fun U h => by_contradiction fun hu => ?_⟩
  have hd := Subgroup.index_dvd_of_le h.le
  have hlt := Subgroup.index_strictAnti h
  have hpu := hG U hu
  obtain ⟨k,hk⟩ := hd
  have hk2 : 2 ≤ k := by
    by_contra! h0
    have := Nat.mul_le_mul_left U.index (show k ≤ 1 by omega)
    rw [mul_one] at this
    omega
  exact hm.not_ge ((Nat.mul_le_mul hk2 hpu).trans_eq ((mul_comm k _).trans hk.symm))

end HerzogSchonheim
