module

public import HerzogSchonheim.TenParity

/-! # Counting the fixed letters of a Sylow two-subgroup -/

public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Equiv Perm Finset
open scoped Classical Pointwise
variable {X : Type*} [Fintype X] [DecidableEq X] {M : Subgroup (Perm X)} [IsPreprimitive M X]

theorem ten_order_eight (hc : Nat.card X = 10) (hs : Smooth235 (Nat.card M))
    (hG : ∀ U : Subgroup M, U ≠ ⊤ → 8 ≤ U.index) (hm : Nat.card M = 720) :
    ∃ a : M, orderOf a = 8 := by
  let Q : Sylow 2 M := Classical.arbitrary _
  let P : Subgroup M := Q
  have hp : Nat.card P = 16 := by rw [show P = _ from rfl,Q.card_eq_multiplicity,hm];decide +kernel
  by_contra! h
  have hh (g : P) (hg : g ≠ 1) : g.val.val.support.card = 8 := by
    have hd := orderOf_dvd_natCard g
    rw [hp] at hd
    have ho : orderOf g ≠ 1 := fun e => hg (orderOf_eq_one_iff.mp e)
    have h8 : orderOf g ≠ 8 := by rw [← orderOf_coe];exact h _
    have h16 : orderOf g ≠ 16 := fun e => h (g.val^2)
      (by rw [orderOf_pow' _ (by decide),orderOf_coe,e];decide)
    have hk := (by decide : ∀ a ∈ Icc 1 16, a ∣ 16 → a ≠ 1 → a ≠ 8 → a ≠ 16 → a = 2 ∨ a = 4)
      _ (mem_Icc.mpr ⟨orderOf_pos _,Nat.le_of_dvd (by decide) hd⟩) hd ho h8 h16
    rcases hk with hk|hk
    · exact ten_involution hc hs hG g.val (by rw [orderOf_coe,hk])
    apply four_fix hc
    · rw [← show orderOf g.val.val = 4 by rw [orderOf_coe,orderOf_coe,hk],pow_orderOf_eq_one]
    · exact ten_involution hc hs hG (g.val^2) (by rw [orderOf_pow' _ (by decide),orderOf_coe,hk];decide)
    exact even_image (fun V h => (by decide : 7 ≤ 8).trans (hG V h)) M.subtype g.val
  let := Fintype.ofFinite P
  have he : Fintype.card P = 16 := (Nat.card_eq_fintype_card.symm).trans hp
  have hu (g : P) : Fintype.card (fixedBy X g) = (if g = 1 then 8 else 0) + 2 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    split
    next e =>
      subst g
      rw [show fixedBy X (1 : P) = Set.univ by ext;simp,Set.ncard_univ,hc]
    next e =>
      have he : fixedBy X g = (↑g.val.val.support : Set X)ᶜ := by
        ext x
        change g.val.val x = x ↔ _
        simp [mem_support]
      rw [he,Set.ncard_compl,Set.ncard_coe_finset,hc,hh g e]
  have ht := sum_card_fixedBy_eq_card_orbits_mul_card_group P X
  simp_rw [hu] at ht
  rw [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,card_univ,he] at ht
  simp only [mem_univ,ite_true,Nat.cast_id] at ht
  omega

end HerzogSchonheim.Exponents
