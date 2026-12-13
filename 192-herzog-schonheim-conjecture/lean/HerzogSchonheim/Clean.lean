module

public import HerzogSchonheim.Contact360
public import Mathlib.GroupTheory.Transfer

/-! # Restricting normalizers by element orders -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Subgroup
open scoped Classical
variable {G : Type*} [Group G] [Finite G]

def Clean (G : Type*) [Group G] : Prop := ∀ g : G, orderOf g ≠ 6 ∧ orderOf g ≠ 15

omit [Finite G] in
theorem Clean.subgroup (h : Clean G) (A : Subgroup G) : Clean A := by
  intro g
  simpa only [Subgroup.orderOf_coe] using h (g : G)

private theorem lacks_pair (h : Clean G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p.Coprime q) (hb : p*q = 6 ∨ p*q = 15) (P : Subgroup G) (hc : Nat.card P = p) :
    ¬q ∣ Nat.card (centralizer (P : Set G) ⊓ normalizer (P : Set G) : Subgroup G) := by
  intro hd
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' q hd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p (G := P) (by rw [hc])
  have he : Commute (x : G) (y : G) := mem_centralizer_iff.mp y.property.1 _ x.property
  have hm := he.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [orderOf_coe,orderOf_coe,hx,hy])
  rw [orderOf_coe,orderOf_coe,hx,hy] at hm
  rcases h ((x : G) * (y : G)) with ⟨h6,h15⟩
  omega

private theorem central_bound {p : ℕ} [Fact p.Prime] (P : Subgroup G)
    (hc : Nat.card P = p) :
    Nat.card (normalizer (P : Set G)) ∣ (p - 1) *
      Nat.card (centralizer (P : Set G) ⊓ normalizer (P : Set G) : Subgroup G) := by
  have hP : IsCyclic P := isCyclic_of_prime_card (p := p) hc
  have key := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
  rw [normalizerMonoidHom_ker, ← index, ← relIndex, hP.card_mulAut, hc, Nat.totient_prime Fact.out] at key
  rw [← relIndex_mul_card (centralizer (P : Set G)) (normalizer (P : Set G))]
  exact mul_dvd_mul_right key _

theorem Clean.five (h : Clean G) (P : Subgroup G) (hc : Nat.card P = 5) :
    ¬3 ∣ Nat.card (normalizer (P : Set G)) := by
  intro hd
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hu := hd.trans (central_bound P hc)
  exact lacks_pair (p := 5) (q := 3) h (by decide) (by decide) P hc (by omega)

theorem Clean.three (h : Clean G) (P : Subgroup G) (hc : Nat.card P = 3) :
    ¬4 ∣ Nat.card (normalizer (P : Set G)) := by
  intro hd
  have hu := hd.trans (central_bound P hc)
  exact lacks_pair (p := 3) (q := 2) h (by decide) (by decide) P hc (by omega)

theorem Clean.noHalf (h : Clean G) : NoHalf G := by
  intro A ha B hb
  have hn : B.Normal := normal_of_index_eq_two hb
  have hB := B.index_mul_card
  rw [ha,hb] at hB
  have he : Nat.card B = 6 := by omega
  let P : Sylow 3 B := Classical.arbitrary _
  have hP : Nat.card P = 3 := by rw [P.card_eq_multiplicity,he];decide +kernel
  have hi := (P : Subgroup B).index_mul_card
  rw [hP,he] at hi
  have ht : (P : Subgroup B).Characteristic := P.characteristic_of_normal
    (normal_of_index_eq_two (by omega))
  let Q := (P : Subgroup B).map B.subtype
  have hq : Q.Normal := by unfold Q;infer_instance
  have hh : Nat.card Q = 3 :=
    (Nat.card_congr ((P : Subgroup B).equivMapOfInjective B.subtype B.subtype_injective).toEquiv).symm.trans hP
  apply (h.subgroup A).three Q hh
  rw [normalizer_eq_top_iff.mpr hq,card_top,ha]
  decide

end HerzogSchonheim.Exponents
