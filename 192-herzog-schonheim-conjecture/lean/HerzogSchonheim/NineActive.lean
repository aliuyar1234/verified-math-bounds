module

public import HerzogSchonheim.TwoThree
import all HerzogSchonheim.SolvableLift
import all HerzogSchonheim.TwinImages

/-! # The nine-point image and the exclusion of degree twelve -/

public section
namespace HerzogSchonheim
open Subgroup Exponents
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {A : Subgroup G}

theorem no_small_solvable (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A ≠ ⊤) {a b : ℕ} (h : A.normalCore.index ∣ 2^a*3^b) : False := by
  let f := QuotientGroup.mk' A.normalCore
  have he : f.ker = A.normalCore := QuotientGroup.ker_mk' _
  have hn : f.ker ≠ ⊤ := fun e => ha (top_unique ((e.symm.trans he).le.trans A.normalCore_le))
  have : Group.IsSolvable (G ⧸ A.normalCore) := solvable_two_three h
  obtain ⟨B,_,hp,hB⟩ := solvable_step f hn
  have ht := hp.dvd_mul.mp ((index_dvd_of_le (he ▸ hB : A.normalCore ≤ B)).trans h)
  have hl := hG B (fun e => hp.ne_one (e ▸ index_top))
  rcases ht with ht | ht
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow ht)
    omega
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow ht)
  omega

theorem nine_active (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 9) : 7 ∣ A.normalCore.index := by
  by_contra hn
  have hn5 : ¬5 ∣ A.normalCore.index := fun h =>
    hn (active_image_interval (by decide : Nat.Prime 5) h (by omega) (by omega)
      (by decide) (by omega))
  have hd := A.index_normalCore_dvd_factorial_index
  rw [ha] at hd
  have hc : Nat.Coprime A.normalCore.index (5*7) :=
    (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hn5).mul_left
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hn)).symm
  exact no_small_solvable hG (A := A) (a := 7) (b := 4)
    (by intro h;rw [h,index_top] at ha;omega) (hc.dvd_of_dvd_mul_left hd)

theorem twelve_eleven (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 12) : 11 ∣ A.normalCore.index := by
  by_contra hn
  have hn7 : ¬7 ∣ A.normalCore.index := fun h =>
    hn (active_image_interval (by decide : Nat.Prime 7) h (by omega) (by omega)
      (by decide) (by omega))
  have hd := A.index_normalCore_dvd_factorial_index
  rw [ha] at hd
  have hc : Nat.Coprime A.normalCore.index (7*11) :=
    (((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hn7).mul_left
      ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr hn)).symm
  have hu : A.normalCore.index ∣ 2^10*3^5*5^2 := hc.dvd_of_dvd_mul_left hd
  have hs : Smooth235 A.normalCore.index := by
    intro q hq hqd
    rcases hq.dvd_mul.mp (hqd.trans hu) with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)))
    exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h)))
  have ht := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
    (Twin.twelve_no_five hG ha hs)).pow_left 2
  exact no_small_solvable hG (A := A) (a := 10) (b := 5)
    (by intro h;rw [h,index_top] at ha;omega) (ht.symm.dvd_of_dvd_mul_right hu)

end HerzogSchonheim
