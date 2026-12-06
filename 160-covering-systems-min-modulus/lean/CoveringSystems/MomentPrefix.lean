import CoveringSystems.InitialPrimes
import CoveringSystems.StatsStep
import CoveringSystems.FinalTail

namespace CoveringSystems.R4
open DivisorModel

private theorem fold_sound (qs : List Nat) (small : ∀ p ∈ qs, p ≤ 100003) (H : Nat) (s : Stats) :
    let bs := qs.filterMap (Schedule.entry H caps)
    let z := qs.foldl advance s
    z.count = s.count+bs.length ∧ (s.mean : Rat)*(bs.map firstFactor).prod ≤ (z.mean : Rat) ∧
      (s.third : Rat)*(bs.map momentFactor).prod ≤ (z.third : Rat) := by
  induction qs generalizing s with
  | nil => simp
  | cons p qs ih =>
    have hp := small p (by simp)
    have hs : ∀ q ∈ qs, q ≤ 100003 := fun q hq => small q (by simp [hq])
    have he := initial_prime_catalogue hp
    have hb := Schedule.primeTest_spec p
    by_cases h : listed p=true
    · have hq := hb.mpr (he.mp h)
      have hh : ∃ b, Schedule.entry H caps p = some b := by simp [Schedule.entry,hq]
      obtain ⟨b,hb'⟩ := hh
      obtain ⟨h0,h1,h3⟩ := ih hs (advance s p)
      have hnext := advance_sound hb' h s
      let rem := qs.filterMap (Schedule.entry H caps)
      have H1 := Rat.mul_le_mul_of_nonneg_right hnext.1 (first_prod_nonneg rem)
      have H3 := Rat.mul_le_mul_of_nonneg_right hnext.2 (product_nonneg rem)
      simp only [List.foldl_cons,List.filterMap_cons,hb',List.length_cons,List.map_cons,List.prod_cons]
      refine ⟨?_,?_,?_⟩
      · simpa [advance,h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h0
      · dsimp [rem] at H1; grind only
      · dsimp [rem] at H3; grind only
    · have hq : Schedule.primeTest p = false := by cases h1 : Schedule.primeTest p <;> first | rfl | exact False.elim (h (he.mpr (hb.mp h1)))
      simpa [Schedule.entry,hq,advance,h] using ih hs s

/-- The two entering moments for the first 9,593 scheduled primes, valid at every depth. -/
theorem certified_initial_moments (H : Nat) :
    let bs := (List.range 100004).filterMap (Schedule.entry H caps)
    bs.length = 9593 ∧ (2^54 : Rat)*(bs.map firstFactor).prod ≤ 655181114318944057 ∧
      (1024 : Rat)*(bs.map momentFactor).prod ≤ 4055902968440 := by
  have hh := fold_sound (List.range 100004) (fun p h => by have := List.mem_range.mp h; omega) H startStats
  have hs := initial_prime_statistics
  change (List.range' 0 100004).foldl advance startStats = _ at hs
  rw [← List.range_eq_range'] at hs
  rw [hs] at hh
  dsimp only at hh ⊢
  obtain ⟨hl,hm,ht⟩ := hh
  refine ⟨?_,?_,ht⟩
  · simpa only [startStats,Nat.zero_add] using hl.symm
  · change ((2^54 : Nat) : Rat)*_ ≤ _ at hm
    simpa only [Rat.natCast_pow,Rat.natCast_ofNat] using hm

end CoveringSystems.R4
