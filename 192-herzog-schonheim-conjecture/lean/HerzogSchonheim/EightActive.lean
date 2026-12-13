module

public import HerzogSchonheim.MarkedPairs
import Mathlib.Tactic.Positivity

/-! # The eight-point image must contain seven -/

public section
namespace HerzogSchonheim
open Subgroup Finset
variable {G : Type*} [Group G] [Finite G]

theorem eight_active (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    {A : Subgroup G} (ha : A.index = 8) : 7 ∣ A.normalCore.index := by
  by_contra hn
  have hn5 : ¬5 ∣ A.normalCore.index := fun h =>
    hn (active_image_interval (by decide : Nat.Prime 5) h (by omega) (by omega)
      (by decide) (by omega))
  have hd := A.index_normalCore_dvd_factorial_index
  rw [ha] at hd
  have hc : Nat.Coprime A.normalCore.index (5*7) :=
    (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hn5).mul_left
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hn)).symm
  have he : A.normalCore.index ∣ 1152 := hc.dvd_of_dvd_mul_left hd
  let L := G ⧸ A.normalCore
  have h8 : 8 ∣ Nat.card L := ha ▸ index_dvd_of_le A.normalCore_le
  have h9 : ¬9 ∣ Nat.card L := eight_image_not_nine hG ha hn
  have hL : Nat.card L ∣ 128*9 := he
  have hl : 0 < Nat.card L := Nat.card_pos
  have ht : ∀ k ∈ Icc 1 1152, k ∣ 128*9 → 8 ∣ k → ¬9 ∣ k →
      ∃ j ∈ range 8, k = 2 * 2^j ∨ k = 3 * 2^j := by decide +kernel
  obtain ⟨j,_,hj⟩ := ht _ (mem_Icc.mpr ⟨hl,Nat.le_of_dvd (by decide) hL⟩) hL h8 h9
  obtain ⟨U,hu⟩ := Sylow.exists_subgroup_card_pow_prime (G := L) 2 (n := j)
    (hj.elim (fun h => h ▸ dvd_mul_left _ _) (fun h => h ▸ dvd_mul_left _ _))
  have hi := U.index_mul_card
  rw [hu] at hi
  have heq : U.index = 2 ∨ U.index = 3 := hj.imp
    (fun h => Nat.eq_of_mul_eq_mul_right (by positivity) (hi.trans h))
    (fun h => Nat.eq_of_mul_eq_mul_right (by positivity) (hi.trans h))
  have hu' := U.index_comap_of_surjective (QuotientGroup.mk'_surjective A.normalCore)
  have := hG _ (fun h => by rw [h,index_top] at hu';omega :
    U.comap (QuotientGroup.mk' A.normalCore) ≠ ⊤)
  omega

end HerzogSchonheim
