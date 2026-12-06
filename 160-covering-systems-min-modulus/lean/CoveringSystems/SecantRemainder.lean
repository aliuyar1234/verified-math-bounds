import CoveringSystems.SecantMoments.G13
import CoveringSystems.RoundThree

namespace CoveringSystems.R4
open DivisorModel StrikeGrid

theorem secant_remainder (H : Nat) : remainder 300000000 H*2^54≤173810674134 := by
  have hh:=SecantMoment.moment300000000 H
  let z:=((finiteStages 300000000 H).map momentFactor).prod
  have he : remainder 300000000 H*(Tail.chargeScale*(16252325:Rat)^2)=z := by
    unfold remainder; rw [PrimeCount.finiteStage_count_at_cutoff H]; exact Rat.div_mul_cancel (by decide +kernel)
  have cap : (Tail.chargeScale*(16252325:Rat)^2)*1024*173810674134 ≥ (2^54:Rat)*5998909207575200 := by decide +kernel
  have pos : 0<(Tail.chargeScale*(16252325:Rat)^2)*1024 := by decide +kernel
  apply Rat.le_of_mul_le_mul_right (c:=(Tail.chargeScale*(16252325:Rat)^2)*1024) _ pos
  change 1024*z≤_ at hh; have scaled:=Rat.mul_le_mul_of_nonneg_left hh (by decide +kernel : (0:Rat)≤2^54); grind only

private theorem scaled_cost (x s c r : Rat) (total : (x+c)*18014398509481984≤33561569230536222)
    (credit : 15165101536838631≤c*18014398509481984) (saving : 382242994889741<18014398509481984*s)
    (rest : r*18014398509481984≤173810674134) : (x-s)+r<1 := by grind only

theorem minimum_modulus_of_secant_saving
    (enough : ∀ H,300000000≤H → 382242994889741<(scale:Rat)*saving 13225 (finiteStages 300000000 H) [1])
    (S : List (Nat × Int)) (hmod : ∀ p∈S,1<p.1) (hdist : (S.map Prod.fst).Nodup)
    (hcov : ∀ n : Int,∃ p∈S,(p.1:Int)∣n-p.2) : ∃ p∈S,p.1≤13224 := by
  apply Classical.byContradiction; intro neg
  have large (p) (hp : p∈S) : 13225≤p.1 := by by_cases le : p.1≤13224; exact False.elim (neg ⟨p,hp,le⟩); omega
  let H:=max (period S) 300000000
  have depth : 300000000≤H := Nat.le_max_right ..
  have forced:=finite_obstruction (H:=H) hmod hdist hcov large (Nat.le_max_left ..) depth
  have U:=scalar300M_after31 (H:=H) (by omega)
  have C:=Census.full_credit (H:=H) (by omega)
  have R:=secant_remainder H
  let bs:=finiteStages 300000000 H
  have T:=scaled_cost (scalarCost 13225 bs [1]) (saving 13225 bs [1]) (creditSum (finiteStages 31 H) (between 31 13224 H)) (remainder 300000000 H) U C (enough H depth) R
  unfold saving at T; change 1≤jointCost 13225 bs [1]+remainder 300000000 H at forced; grind only

end CoveringSystems.R4
