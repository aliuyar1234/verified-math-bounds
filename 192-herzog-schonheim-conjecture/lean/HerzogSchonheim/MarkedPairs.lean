module

public import HerzogSchonheim.FifteenPartner
import all HerzogSchonheim.SevenMass

/-! # Divisibility after removing the marked factor of seven -/

public section
namespace HerzogSchonheim
open Subgroup MulAction
open scoped Pointwise Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*}
    {H : ι → Subgroup G} {g : ι → G} {i j : ι} {t : ℕ}

theorem IsPartition.marked_pair (P : IsPartition H g)
    (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    (hi : Mark (H i)) (hj : ¬Mark (H j)) (he : (H i).index = 7*t) :
    ¬t.Coprime (H j).index := by
  have hij : i ≠ j := by intro e;subst j;contradiction
  obtain ⟨U,hu,h7,h5⟩ := hi
  obtain ⟨h0,h1⟩ := full_slice (H := H) (g := g)
    ((unmarked_full hG h7 h5 hj).trans h7.symm) (g i)
  have hh := P.fiber_not_coprime hij (show Touch H g U (g i) i from
    ⟨1,by simpa using mem_own H g i⟩) h0
  have ht : (H i).relIndex U = t := by
    have := relIndex_mul_index hu
    rw [h7,he] at this
    omega
  rwa [ht,h1] at hh

theorem Mark.factor_or_divides {A B : Subgroup G} (h : Mark B) (he : B.index = 7*t) :
    (∃ U : Subgroup G, A.normalCore ≤ U ∧ U.index = 7 ∧ ¬5 ∣ U.normalCore.index) ∨
    (B ⊔ A.normalCore).index ∣ t := by
  obtain ⟨U,hu,h7,h5⟩ := h
  by_cases hk : A.normalCore ≤ U
  · exact .inl ⟨U,hk,h7,h5⟩
  right
  have ht : U ⊔ A.normalCore = ⊤ := (isCoatom_of_index_prime
    (by rw [h7];decide : U.index.Prime)).2 _ (lt_of_le_not_ge le_sup_left
      fun h => hk (le_sup_right.trans h))
  have h1 := normal_index_split U A.normalCore
  rw [ht,index_top,mul_one,h7] at h1
  have hd := relIndex_dvd_of_le_left A.normalCore hu
  rw [h1] at hd
  have hh := normal_index_split B A.normalCore
  rw [he] at hh
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7)
    ((mul_dvd_mul_right hd _).trans (dvd_of_eq hh))

theorem Mark.no_image {A B : Subgroup G} (h : Mark B) (he : B.index = 7*t)
    (hn : ¬7 ∣ A.normalCore.index) : (B ⊔ A.normalCore).index ∣ t :=
  (h.factor_or_divides he).resolve_left (by
    rintro ⟨U,hu,h7,_⟩
    exact hn (h7 ▸ index_dvd_of_le hu))

end HerzogSchonheim
