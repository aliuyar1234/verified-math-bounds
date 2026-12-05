import CrossingLemma.FivePlaneBudget
import CrossingLemma.Disk
namespace CrossingLemma
open FivePlane

theorem simple_5_planar_440_63 {n m X} (D : BFKPHBlockHypothesis false (63/220) (1/5) 0 n m X) :
    m ≤ 440/63*(n-2) := by have := sum_accounts (r := false) (fun h => nomatch h) D coarse_rows; grind

theorem simple_5_planar_160_23 {n m X} (D : BFKPHBlockHypothesis true (23/80) (1/5) 0 n m X) :
    m ≤ 160/23*(n-2) := by have := sum_accounts (fun _ => @Disk.finite_disk_signature) D refined_rows; grind

theorem weighted_5_plane_4613_16 {n m X}
    (D : BFKPHBlockHypothesis true (23/80+13/8*(1/2000)) (1/5+1/2000) (1/2000) n m X) :
    4613/16*m-2000*(n-2) ≤ X := by have := sum_accounts (fun _ => @Disk.finite_disk_signature) D weighted_rows; grind
end CrossingLemma
