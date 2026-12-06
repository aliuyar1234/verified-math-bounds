import CoveringSystems.CensusRows.Sum13219
import CoveringSystems.SavingRows.Responses
import CoveringSystems.SavingRows.Refinements

namespace CoveringSystems.Census
open StrikeGrid

theorem full_credit {H : Nat} (depth : 60≤H) :
    15165101536838631≤creditSum (R4.finiteStages 31 H) (R4.between 31 13224 H)*(scale:Rat) := by
  have before := through13219 depth
  have rest := Rat.mul_nonneg (creditSum_nonneg (R4.finiteStages 13219 H) (R4.between 13219 13224 H))
    (Rat.natCast_nonneg (a:=scale))
  exact sum_credit (start:=31) (mid:=13219) (stop:=13224) (x:=15165101536838631) (y:=0) (by decide) (by decide) before rest

end CoveringSystems.Census

namespace CoveringSystems.R4
open DivisorModel StrikeGrid

private theorem combine (c s : Rat) (C : 15165101536838631≤c*(scale:Rat))
    (B : 382677818476884≤(scale:Rat)*s) : 15547692984417134<(c+s)*(scale:Rat) := by
  change _≤c*18014398509481984 at C
  change _≤18014398509481984*s at B
  change _< _*18014398509481984; grind only

theorem minimum_modulus_of_backward_sources
    (facts : ∀ H,300000000≤H → SavingLedger.Core.Calculated.Remaining H)
    (S : List (Nat × Int))
    (hmod : ∀ p ∈ S, 1 < p.1)
    (hdist : (S.map Prod.fst).Nodup)
    (hcov : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ (n - p.2)) :
    ∃ p ∈ S, p.1 ≤ 13224 := by
  apply minimum_modulus_of_credits _ S hmod hdist hcov
  intro H h
  exact combine _ _ (Census.full_credit (H:=H) (by omega))
    (SavingLedger.Core.Calculated.backward_of_responses (by omega) (facts H h))

end CoveringSystems.R4
