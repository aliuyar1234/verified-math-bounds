module

public import HerzogSchonheim.TenTrans

/-! # A three-set inside a nine-point orbit has a disjoint translate -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Finset
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [MulAction G X]

theorem avoid_three (S : Finset X) (hs : S.card = 3)
    (ho : ∀ x ∈ S, (orbit G x).ncard = 9) :
    ∃ g : G, ∀ x ∈ S, g • x ∉ S := by
  let := Fintype.ofFinite G
  let C (g : G) : ℕ := ∑ x ∈ S, ∑ y ∈ S, if g • x = y then (1 : ℕ) else 0
  have hh (x : X) (hx : x ∈ S) (y : X) :
      9 * (∑ g : G, if g • x = y then (1 : ℕ) else 0) ≤ Fintype.card G := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    by_cases h : ∃ t : G, t • x = y
    swap
    · have he : univ.filter (fun g : G => g • x = y) = ∅ := by
        ext g
        simp
        exact fun e => h ⟨g,e⟩
      simp [he]
    obtain ⟨t,rfl⟩ := h
    have he : (↑(univ.filter (fun g : G => g • x = t • x)) : Set G) = t • (stabilizer G x : Set G) := by
      ext g
      rw [mem_coe,mem_filter,mem_leftCoset_iff]
      change _ ↔ t⁻¹*g ∈ stabilizer G x
      rw [mem_stabilizer_iff,mul_smul,inv_smul_eq_iff]
      simp
    rw [← Set.ncard_coe_finset,he,Set.ncard_smul_set,← Nat.card_coe_set_eq,
      ← ho x hx,← index_stabilizer]
    change (stabilizer G x).index * Nat.card (stabilizer G x) ≤ Fintype.card G
    rw [index_mul_card,Nat.card_eq_fintype_card]
  have hu : 9 * (∑ g : G, C g) ≤ 9 * Fintype.card G := by
    unfold C
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset G)) (t := S)]
    rw [mul_sum]
    conv_lhs => arg 2;ext;rw [mul_sum]
    have h := sum_le_sum (s := S) (fun x hx => sum_le_sum (s := S) (fun y _ => hh x hx y))
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,hs,show (9:ℕ) = 3*3 by decide,mul_assoc] using h
  by_contra! h
  have hl (g : G) : 1 ≤ C g := by
    obtain ⟨x,hx,hgx⟩ := h g
    apply le_trans _ (single_le_sum (f := fun z => ∑ y ∈ S, if g • z = y then (1 : ℕ) else 0)
      (fun z _ => Nat.zero_le _) hx)
    simp [hgx]
  have he : 1 < C 1 := by simp [C,hs]
  have := sum_lt_sum (s := (univ : Finset G)) (fun g _ => hl g) ⟨1,mem_univ _,he⟩
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Nat.cast_id] at this
  omega

end HerzogSchonheim

