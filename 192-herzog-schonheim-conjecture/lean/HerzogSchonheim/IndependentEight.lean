module

public import HerzogSchonheim.EightSeventy

/-! # Independence of two eight-point actions with different seven-point factors -/

@[expose] public section
namespace HerzogSchonheim
open Subgroup Finset
open scoped Pointwise Classical
variable {G : Type*} [Group G] [Finite G] {A F X : Subgroup G}

def Chosen (X : Subgroup G) : Prop :=
  Mark X ∨ (56 ∣ X.index ∧ ∃ F : Subgroup G, F.index = 8 ∧ HasSevenFactor F ∧
    8 ∣ (X ⊔ F.normalCore).index)

def Added (X : Subgroup G) : Prop := Chosen X ∨ 200 ∣ X.index

theorem independent_eight (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : ¬HasSevenFactor A) (hf : F.index = 8) (hs : HasSevenFactor F) :
    A.normalCore ⊔ F.normalCore = ⊤ := by
  let T := A.normalCore ⊔ F.normalCore
  have h5 : ¬5 ∣ F.normalCore.index := hs.no_five hG hf
  have hd := F.index_normalCore_dvd_factorial_index
  rw [hf] at hd
  have h9 := eight_no_nine hG hf h5
  obtain ⟨U,hu,h7,hu5⟩ := hs
  have ht : T ⊔ U = ⊤ := (isCoatom_of_index_prime (by rw [h7];decide : U.index.Prime)).2 _
    (lt_of_le_not_ge le_sup_right fun h => ha ⟨U,le_sup_left.trans (le_sup_left.trans h),h7,hu5⟩)
  have he := normal_index_split U T
  rw [sup_comm,ht,index_top,mul_one,h7] at he
  have hh : 7 ∣ F.normalCore.relIndex T := he ▸ relIndex_dvd_of_le_left T hu
  have ht' : F.normalCore ≤ T := le_sup_right
  have hd' := index_dvd_of_le ht'
  have hn : ¬7 ∣ T.index := by
    intro h
    have hu := Nat.mul_dvd_mul hh h
    rw [relIndex_mul_index ht'] at hu
    exact (by decide : ¬7*7 ∣ Nat.factorial 8) (hu.trans hd)
  have hnd : ¬9 ∣ T.index := fun h => h9 (h.trans hd')
  have hc : Nat.Coprime T.index (5*7) :=
    (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (fun h => h5 (h.trans hd'))).mul_left
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hn)).symm
  have hu : T.index ∣ 128*9 := hc.dvd_of_dvd_mul_left (hd'.trans hd)
  by_contra ht
  have hl : 7 ≤ T.index := hG _ ht
  let L := G ⧸ T
  have hL : Nat.card L ∣ 128*9 := hu
  have hl' : 7 ≤ Nat.card L := hl
  have h9' : ¬9 ∣ Nat.card L := hnd
  have htest : ∀ k ∈ Icc 7 1152, k ∣ 128*9 → ¬9 ∣ k →
      ∃ j ∈ range 8, k = 2 * 2^j ∨ k = 3 * 2^j := by decide +kernel
  obtain ⟨j,_,hj⟩ := htest _ (mem_Icc.mpr ⟨hl',Nat.le_of_dvd (by decide) hL⟩) hL h9'
  obtain ⟨V,hv⟩ := Sylow.exists_subgroup_card_pow_prime (G := L) 2 (n := j)
    (hj.elim (fun h => h ▸ dvd_mul_left _ _) (fun h => h ▸ dvd_mul_left _ _))
  have hi := V.index_mul_card
  rw [hv] at hi
  have heq : V.index = 2 ∨ V.index = 3 := hj.imp
    (fun h => Nat.eq_of_mul_eq_mul_right (by positivity) (hi.trans h))
    (fun h => Nat.eq_of_mul_eq_mul_right (by positivity) (hi.trans h))
  have hv' := V.index_comap_of_surjective (QuotientGroup.mk'_surjective T)
  have := hG _ (fun h => by rw [h,index_top] at hv';omega :
    V.comap (QuotientGroup.mk' T) ≠ ⊤)
  omega

theorem chosen_plain {a b : G} (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (hi : A.index = 8) (ha : ¬HasSevenFactor A) (hx : Chosen X) (hm : ¬Mark X)
    (hd : Disjoint (a • (A : Set G)) (b • (X : Set G))) : 56 ∣ X.index ∧ 224 ≤ X.index := by
  obtain ⟨h56,F,hf,hs,hh⟩ := hx.resolve_left hm
  let V := X ⊔ F.normalCore
  have he : V ⊔ A.normalCore = ⊤ := by
    rw [sup_comm]
    exact top_unique ((independent_eight hG ha hf hs).ge.trans
      (sup_le_sup_left (show F.normalCore ≤ V from le_sup_right) A.normalCore))
  have hu := normal_index_split V A.normalCore
  rw [he,index_top,mul_one] at hu
  have hh' : 8 ∣ X.relIndex A.normalCore := (hh.trans (dvd_of_eq hu.symm)).trans
    (relIndex_dvd_of_le_left _ le_sup_left)
  have hdiv := (mul_dvd_mul_right hh' _).trans (dvd_of_eq (normal_index_split X A.normalCore))
  have h : 0 < X.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
  have ht := plain_eight hG hi ha hd
  dsimp only at ht
  exact ⟨h56,by rcases ht with h1 | h1 | h1 | h1 <;> have := (Nat.mul_dvd_mul (dvd_refl 8) h1).trans hdiv <;> omega⟩

end HerzogSchonheim

