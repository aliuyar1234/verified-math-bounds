module

public import HerzogSchonheim.EightBlocks
public import HerzogSchonheim.EightActive

/-! # Divisibility restrictions from actions of degree sixteen, eighteen and twenty -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {A B C : Subgroup G} {a b : G}

theorem eight_partner (ha : A.index = 8) (h7 : 7 ∣ A.normalCore.index)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) : 8 ∣ B.index ∨ 14 ∣ B.index := by
  by_cases h : 7 ∣ B.index
  · have hh : 2 ∣ B.index := by
      by_contra hn
      apply not_coprime_of_disjoint hd
      rw [ha]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hn).pow_left 3
    omega
  obtain ⟨j,hj,hjd⟩ := active_partner (by decide : Nat.Prime 7) h7 (by omega) (by omega) hd h
  rw [ha] at hj hjd
  exact .inl (by simpa [show j = 1 by simpa using hj] using hjd)

theorem section_multiple (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (h : A ≤ C) (hi : 2*C.index = A.index)
    (hc : C.index = 8 ∧ 5 ∣ C.normalCore.index ∨
      (C.index = 9 ∨ C.index = 10) ∧ 7 ∣ C.normalCore.index)
    (ht : orbit C (QuotientGroup.mk (1:G) : G ⧸ B) = Set.univ)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    (if C.index = 8 then 8 else 16) ∣ B.index := by
  have h2 := Nat.eq_of_mul_eq_mul_right (show 0 < C.index by omega)
    ((relIndex_mul_index h).trans hi.symm)
  have hl := block_characters hG h h2 hc
  obtain ⟨k,hk⟩ := block_power h hi
  refine dvd_trans ?_ (section_dvd h h2 ht hd)
  rw [hk] at hl ⊢
  split
  · exact pow_dvd_pow 2 (show 3 ≤ k by
      by_contra! hh
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) hh
      omega)
  exact pow_dvd_pow 2 (show 4 ≤ k by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 3)
    omega)

theorem sixteen_blocks (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 16) (hn : ¬IsPreprimitive G (G ⧸ A))
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) : 8 ∣ B.index ∨ 14 ∣ B.index := by
  have : Nontrivial (G ⧸ A) := Finite.one_lt_card_iff_nontrivial.mp
    (show 1 < A.index by omega)
  rw [← isCoatom_stabilizer_iff_preprimitive G (QuotientGroup.mk (1:G) : G ⧸ A),
      stabilizer_quotient] at hn
  unfold IsCoatom at hn
  push Not at hn
  obtain ⟨C,hC,hne⟩ := hn (by intro h;rw [h,index_top] at ha;omega)
  have hc : C.index = 8 := by
    have hl := hG _ hne
    have hu := index_strictAnti hC
    have hh := index_dvd_of_le hC.le
    rw [ha] at hh
    exact (by decide : ∀ k ∈ Finset.Ico 7 16, k ∣ 16 → k = 8) _
      (Finset.mem_Ico.mpr (by omega)) hh
  by_cases h5 : 5 ∣ C.normalCore.index
  swap
  · exact eight_small_blocks hG ha hC.le hc h5 hd
  rcases disjoint_or_full B C with ⟨g,hg⟩ | ht
  · exact eight_partner hc (eight_active hG hc) hg
  exact .inl (by simpa [hc] using section_multiple hG hC.le (by omega) (.inl ⟨hc,h5⟩) ht hd)

theorem eighteen_blocks (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 18) (h : A ≤ C) (hc : C.index = 9)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    9 ∣ B.index ∨ 84 ∣ B.index ∨ 16 ∣ B.index := by
  have h7 := nine_active hG hc
  rcases disjoint_or_full B C with ⟨g,hg⟩ | ht
  · exact (nine_partner hc h7 hg).imp_right Or.inl
  exact .inr (.inr (by simpa [hc] using section_multiple hG h (by omega) (.inr ⟨.inl hc,h7⟩) ht hd))

theorem twenty_blocks (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 20) (h : A ≤ C) (hc : C.index = 10) (h7 : 7 ∣ A.normalCore.index)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    10 ∣ B.index ∨ 45 ∣ B.index ∨ 42 ∣ B.index ∨ 16 ∣ B.index := by
  have h7' := active_pair_blocks h (by omega) h7
  rcases disjoint_or_full B C with ⟨g,hg⟩ | ht
  · exact (ten_partner hc h7' hg).imp_right (Or.imp_right Or.inl)
  exact .inr (.inr (.inr (by simpa [hc] using section_multiple hG h (by omega) (.inr ⟨.inr hc,h7'⟩) ht hd)))

end HerzogSchonheim
