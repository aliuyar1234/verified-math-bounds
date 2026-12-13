module

public import HerzogSchonheim.TwinResidual
public import HerzogSchonheim.TwoThree
import Mathlib.GroupTheory.Transfer

/-! # The binary comparison at every divisor of 168 -/

public section
namespace HerzogSchonheim.Exponents
open Subgroup Finset
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Fintype G] {n : ℕ}

private theorem simple_dvd [IsSimpleGroup G] (hd : Nat.card G ∣ 168)
    (h7 : 7 ∣ Nat.card G) : Nat.card G = 7 ∨ Nat.card G = 168 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 7 G := Classical.arbitrary _
  let T := normalizer ((P : Subgroup G) : Set G)
  have hc : Nat.card P = 7 := by
    have hh := ((Fact.out : Nat.Prime 7).dvd_mul.mp
      (show 7 ∣ (P : Subgroup G).index * Nat.card P by rwa [index_mul_card])).resolve_left P.not_dvd_index
    obtain ⟨k,hk⟩ := P.isPGroup'.exists_card_eq
    rcases k with _ | _ | k
    · rw [hk,pow_zero] at hh
      contradiction
    · simpa using hk
    have ht := (P : Subgroup G).card_subgroup_dvd_card.trans hd
    exact False.elim ((by decide : ¬7^2 ∣ 168) ((pow_dvd_pow 7 (show 2 ≤ k+2 by omega)).trans (hk ▸ ht)))
  have hi : T.index ≡ 1 [MOD 7] := by
    rw [← show Nat.card (Sylow 7 G) = T.index from P.card_eq_index_normalizer]
    exact card_sylow_modEq_one _ _
  have hl : 7 ∣ Nat.card T := (dvd_of_eq hc.symm).trans <| card_dvd_of_le (le_normalizer : (P : Subgroup G) ≤ T)
  have hh := T.index_mul_card
  have ht : T.index ∣ 24 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7)
    ((Nat.mul_dvd_mul hl (dvd_refl T.index)).trans ((dvd_of_eq T.card_mul_index).trans hd))
  have test : ∀ i ∈ Icc 1 24, i ∣ 24 → i ≡ 1 [MOD 7] → i = 1 ∨ i = 8 := by decide +kernel
  rcases test _ (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos ht (by decide),Nat.le_of_dvd (by decide) ht⟩) ht hi with h | h
  · have hN : (P : Subgroup G).Normal := normalizer_eq_top_iff.mp (index_eq_one.mp h)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G) with h | h
    · rw [h,card_bot] at hc;contradiction
    rw [h,card_top] at hc
    exact .inl hc
  rw [h] at hh
  have hd' : Nat.card T ∣ 21 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8)
    ((dvd_of_eq hh).trans hd)
  have he : Nat.card T = 7 ∨ Nat.card T = 21 :=
    (by decide : ∀ i ∈ Icc 1 21, i ∣ 21 → 7 ∣ i → i = 7 ∨ i = 21)
      _ (mem_Icc.mpr ⟨Nat.card_pos,Nat.le_of_dvd (by decide) hd'⟩) hd' hl
  rcases he with he | he
  swap
  · exact .inr (by omega)
  have he' : (P : Subgroup G) = T :=
    eq_of_le_of_card_ge le_normalizer (by rw [he,hc])
  have ht := isCyclic_of_prime_card (p := 7) hc
  have hh' : normalizer (P : Set G) ≤ centralizer (P : Set G) := by
    change T ≤ _
    rw [← he']
    intro x hx y hy
    let := IsCyclic.commGroup (α := P)
    exact congrArg Subtype.val (mul_comm (⟨y,hy⟩ : P) ⟨x,hx⟩)
  let L := (MonoidHom.transferSylow P hh').ker
  have hL : L.index = 7 := (MonoidHom.ker_transferSylow_isComplement' P hh').symm.index_eq_card.trans hc
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with h | h
  · rw [h,index_bot] at hL;exact .inl hL
  rw [h,index_top] at hL;contradiction

theorem dvd168_psi (hd : Nat.card G ∣ 168) (hn : 0 < n) (hp : 168 ∣ n) (h7 : 70 ∣ n) :
    UnitBound.{u,v} (psi n) G := by
  have hc := (psi_scheme hn h7).1.of_dvd (hd.trans hp)
  intro I
  induction he : Nat.card G using Nat.strong_induction_on generalizing G I with
  | _ k ih =>
    rw [← he]
    cases subsingleton_or_nontrivial G with
    | inl h => exact trivial_bound hc (Nat.card_eq_one_iff_unique.mpr ⟨h,inferInstance⟩)
    | inr h =>
      by_cases hs : ∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤
      · have : IsSimpleGroup G := ⟨fun N hN => hs N hN⟩
        by_cases ht : 7 ∣ Nat.card G
        · rcases simple_dvd hd ht with h | h
          · exact prime_comparison hc (by rw [h];decide)
          exact simple168_psi h hn hp h7
        have h2 : Nat.card G ∣ 2^3*3^1 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr ht).symm.dvd_of_dvd_mul_left hd
        have := solvable_two_three h2
        exact solvable_comparison hc
      push Not at hs
      obtain ⟨N,hN,hb,ht⟩ := hs
      have h1 : Nat.card N < k := by
        rw [← he,← N.index_mul_card]
        exact lt_mul_of_one_lt_left Nat.card_pos (one_lt_index_of_ne_top ht)
      have h2 : N.index < k := by
        rw [← he,← N.index_mul_card]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite)
          (Finite.one_lt_card_iff_nontrivial.mpr (N.nontrivial_iff_ne_bot.mpr hb))
      let := Fintype.ofFinite N
      let := Fintype.ofFinite (G ⧸ N)
      exact UnitBound.extend.{u,v} hc (fun {I} => ih _ h1 (G := N) (N.card_subgroup_dvd_card.trans hd)
        (hc.of_dvd N.card_subgroup_dvd_card) rfl)
        (fun {I} => ih _ h2 (G := G ⧸ N) (N.index_dvd_card.trans hd) (hc.of_dvd N.index_dvd_card) rfl)

end HerzogSchonheim.Exponents

