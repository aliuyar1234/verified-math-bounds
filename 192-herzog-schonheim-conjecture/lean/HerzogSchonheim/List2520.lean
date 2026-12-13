module

public import HerzogSchonheim.SmallComplements

/-! # The orders needed for the comparison on the alternating group of degree seven -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open Subgroup Finset
open scoped Classical
variable {M : Subgroup Alt7}

def orders := [1,2,3,4,5,6,7,8,9,10,12,18,20,21,24,36,60,72,120,168,360]

theorem sylow_size {p : ℕ} [Fact p.Prime] (hp : p = 5 ∨ p = 7)
    (hd : p ∣ Nat.card M) (P : Sylow p M) : Nat.card P = p := by
  have hh := ((Fact.out : p.Prime).dvd_mul.mp
    (show p ∣ (P : Subgroup M).index * Nat.card P by rwa [index_mul_card])).resolve_left P.not_dvd_index
  obtain ⟨k,hk⟩ := P.isPGroup'.exists_card_eq
  rcases k with _ | _ | k
  · rw [hk,pow_zero] at hh
    exact False.elim ((Fact.out : p.Prime).not_dvd_one hh)
  · simpa using hk
  have ht := (P : Subgroup M).card_subgroup_dvd_card.trans
    (M.card_subgroup_dvd_card.trans (dvd_of_eq seven_card))
  have := (pow_dvd_pow p (show 2 ≤ k+2 by omega)).trans (hk ▸ ht)
  rcases hp with rfl | rfl <;> contradiction

set_option maxHeartbeats 250000

theorem order_list (hM : M ≠ ⊤) : Nat.card M ∈ orders := by
  have hd := M.card_subgroup_dvd_card.trans (dvd_of_eq seven_card)
  have he : ¬7 ∣ Nat.card M ∨ ¬5 ∣ Nat.card M :=
    or_iff_not_imp_left.mpr fun h7 h5 => hM (seven_full M h5 (not_not.mp h7))
  by_cases h7 : 7 ∣ Nat.card M
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have h5 := he.resolve_left (not_not.mpr h7)
    have h72 : Nat.card M ∣ 504 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm.dvd_of_dvd_mul_left hd
    let P : Sylow 7 M := Classical.arbitrary _
    have hc := sylow_size (.inr rfl) h7 P
    let T := normalizer ((P : Subgroup M) : Set M)
    have hT : Nat.card T ∣ 21 := nor_seven (M := M) (P : Subgroup M) hc
    have hi : T.index ≡ 1 [MOD 7] := by
      rw [← show Nat.card (Sylow 7 M) = T.index from P.card_eq_index_normalizer]
      exact card_sylow_modEq_one _ _
    have hl : 7 ∣ Nat.card T := (dvd_of_eq hc.symm).trans <| card_dvd_of_le (le_normalizer : (P : Subgroup M) ≤ T)
    have hh := T.index_mul_card
    have ht : T.index ∣ 72 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7)
      ((Nat.mul_dvd_mul hl (dvd_refl T.index)).trans ((dvd_of_eq T.card_mul_index).trans h72))
    have test : ∀ i ∈ Icc 1 72, i ∣ 72 → i ≡ 1 [MOD 7] → ∀ k ∈ Icc 1 21, k ∣ 21 →
        7 ∣ k → i*k ∣ 504 → i*k ∈ orders ∨ k = 7 := by decide +kernel
    have hv := test _ (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos ht (by decide),Nat.le_of_dvd (by decide) ht⟩)
      ht hi _ (mem_Icc.mpr ⟨Nat.card_pos,Nat.le_of_dvd (by decide) hT⟩) hT hl ((dvd_of_eq hh).trans h72)
    rw [hh] at hv
    rcases hv with h | h
    · exact h
    obtain ⟨B,hB,hb⟩ := prime_complement P hc h
    rw [seven_complement h7 B hb]
    decide
  have h360 : Nat.card M ∣ 360 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm.dvd_of_dvd_mul_left hd
  by_cases h5 : 5 ∣ Nat.card M
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let P : Sylow 5 M := Classical.arbitrary _
    have hc := sylow_size (.inl rfl) h5 P
    let T := normalizer ((P : Subgroup M) : Set M)
    have hT : Nat.card T ∣ 20 := nor_five (M := M) (P : Subgroup M) hc h7
    have hi : T.index ≡ 1 [MOD 5] := by
      rw [← show Nat.card (Sylow 5 M) = T.index from P.card_eq_index_normalizer]
      exact card_sylow_modEq_one _ _
    have hl : 5 ∣ Nat.card T := (dvd_of_eq hc.symm).trans <| card_dvd_of_le (le_normalizer : (P : Subgroup M) ≤ T)
    have hh := T.index_mul_card
    have ht : T.index ∣ 72 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5)
      ((Nat.mul_dvd_mul hl (dvd_refl T.index)).trans ((dvd_of_eq T.card_mul_index).trans h360))
    have test : ∀ i ∈ Icc 1 72, i ∣ 72 → i ≡ 1 [MOD 5] → ∀ k ∈ Icc 1 20, k ∣ 20 →
        5 ∣ k → i*k ∣ 360 → i*k ∈ orders ∨ k = 5 ∧ (i*k = 30 ∨ i*k = 180) := by decide +kernel
    have hv := test _ (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos ht (by decide),Nat.le_of_dvd (by decide) ht⟩)
      ht hi _ (mem_Icc.mpr ⟨Nat.card_pos,Nat.le_of_dvd (by decide) hT⟩) hT hl ((dvd_of_eq hh).trans h360)
    rw [hh] at hv
    rcases hv with h | ⟨h,hm⟩
    · exact h
    obtain ⟨B,hB,hb⟩ := prime_complement P hc h
    exact False.elim (five_complement hm B hb)
  have ht : Nat.card M ∣ 72 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm.dvd_of_dvd_mul_left h360
  exact (by decide +kernel : ∀ a ∈ Icc 1 72, a ∣ 72 → a ∈ orders)
    _ (mem_Icc.mpr ⟨Nat.card_pos,Nat.le_of_dvd (by decide) ht⟩) ht

end HerzogSchonheim.Exponents.Alt7
