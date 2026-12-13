module

public import HerzogSchonheim.Clean
public import HerzogSchonheim.Table360

/-! # The subgroup index list of the simple group on six letters -/

public section
namespace HerzogSchonheim.Exponents
open Finset Subgroup
open scoped Classical
variable {G : Type*} [Group G] [Finite G]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem nor_five (hg : Nat.card G = 360) (h : Clean G) (P : Subgroup G)
    (hc : Nat.card P = 5) : Nat.card (normalizer (P : Set G)) = 10 := by
  let Q : Sylow 5 G := Sylow.ofCard P (by rw [hc,hg];decide +kernel)
  have he : Nat.card (Sylow 5 G) = (normalizer (P : Set G)).index := Q.card_eq_index_normalizer
  have hd : Nat.card (Sylow 5 G) ∣ P.index := Q.card_dvd_index
  have hi := P.index_mul_card
  rw [hc,hg] at hi
  rw [show P.index = 72 by omega] at hd
  have ha := card_sylow_modEq_one 5 G
  have ht : ∀ i ∈ range 73, i ∣ 72 → i ≡ 1 [MOD 5] → i = 1 ∨ i = 6 ∨ i = 36 := by decide
  have hl := ht _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd))) hd ha
  have hu := (normalizer (P : Set G)).index_mul_card
  rw [← he,hg] at hu
  have hn := h.five P hc
  rcases hl with h1 | h1 | h1 <;> rw [h1] at hu <;> omega

private theorem small_five (hg : Nat.card G = 360) (h : Clean G) (A : Subgroup G)
    (hc : Nat.card A ∈ ({15,20,40,45} : Finset ℕ)) : False := by
  let P : Sylow 5 A := Classical.arbitrary _
  have hp : Nat.card P = 5 := by
    rw [P.card_eq_multiplicity]
    exact (show ∀ a ∈ ({15,20,40,45} : Finset ℕ), 5 ^ a.factorization 5 = 5 by
      decide +kernel) _ hc
  have hi := (P : Subgroup A).index_mul_card
  rw [hp] at hi
  have ht : (P : Subgroup A).index ∈ ({3,4,8,9} : Finset ℕ) := by
    simp at hc ⊢
    omega
  have hd := P.card_dvd_index
  have he : Nat.card (Sylow 5 A) = 1 := by
    have hu := Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) hd
    exact (show ∀ i ∈ ({3,4,8,9} : Finset ℕ), ∀ j ∈ range (i+1), j ∣ i →
        j ≡ 1 [MOD 5] → j = 1 by decide) _ ht _ (mem_range.mpr (Nat.lt_succ_of_le hu))
        hd (card_sylow_modEq_one 5 A)
  have hn : (P : Subgroup A).Normal := normalizer_eq_top_iff.mp
    (index_eq_one.mp (P.card_eq_index_normalizer.symm.trans he))
  let Q := (P : Subgroup A).map A.subtype
  have hq : Nat.card Q = 5 :=
    (Nat.card_congr ((P : Subgroup A).equivMapOfInjective A.subtype A.subtype_injective).toEquiv).symm.trans hp
  have hl : A ≤ normalizer (Q : Set G) := by
    apply le_normalizer_iff.mpr
    rintro a ha _ ⟨x,hx,rfl⟩
    exact ⟨_,hn.conj_mem x hx (⟨a,ha⟩ : A),rfl⟩
  have hu := card_dvd_of_le hl
  rw [nor_five hg h Q hq] at hu
  have := Nat.le_of_dvd (by decide) hu
  simp at hc
  omega

private theorem no_thirty (hg : Nat.card G = 360) (h : Clean G) (A : Subgroup G)
    (hc : Nat.card A = 30) : False := by
  let P : Sylow 2 A := Classical.arbitrary _
  have hp : Nat.card P = 2 := by rw [P.card_eq_multiplicity,hc];decide +kernel
  have hi := (P : Subgroup A).index_mul_card
  rw [hp,hc] at hi
  have hc' : IsCyclic P := isCyclic_of_prime_card (p := 2) hp
  have hm : (Nat.card A).minFac = 2 := by rw [hc];decide
  let B := (MonoidHom.transferSylow P (hc'.normalizer_le_centralizer hm)).ker
  have hb : (P : Subgroup A).index = Nat.card B := (hc'.isComplement' hm).index_eq_card
  have he : Nat.card (B.map A.subtype) = 15 :=
    (Nat.card_congr (B.equivMapOfInjective A.subtype A.subtype_injective).toEquiv).symm.trans
      (by omega)
  exact small_five hg h _ (by rw [he];decide)

theorem simple360_list [IsSimpleGroup G] (hg : Nat.card G = 360) (h : Clean G)
    (A : Subgroup G) (ha : A ≠ ⊤) : A.index ∈ deg360 := by
  have hmin : 6 ≤ A.index := by
    have he := (IsSimpleGroup.eq_bot_or_eq_top_of_normal A.normalCore).resolve_right
      (fun he => ha (top_unique (he.ge.trans A.normalCore_le)))
    have hh := A.index_normalCore_dvd_factorial_index
    rw [he,index_bot,hg] at hh
    by_contra! hlt
    exact (by decide : ¬360 ∣ Nat.factorial 5) (hh.trans (Nat.factorial_dvd_factorial (by omega)))
  have ht : ∀ i ∈ Icc 6 360, i ∣ 360 → i ∈ deg360 ∨ 360/i ∈ ({15,20,40,45} : Finset ℕ) ∨
      360/i = 30 := by decide +kernel
  have hd := A.index_dvd_card
  rw [hg] at hd
  have hh := ht _ (mem_Icc.mpr ⟨hmin,Nat.le_of_dvd (by decide) hd⟩) hd
  have he : 360 / A.index = Nat.card A := by
    conv_lhs => rw [← hg,← A.card_mul_index]
    exact Nat.mul_div_cancel _ (by omega)
  rw [he] at hh
  exact hh.resolve_right (fun hs => hs.elim (small_five hg h A) (no_thirty hg h A))

end HerzogSchonheim.Exponents
