import AmbidextrousSofa.Branches.Batch0
import AmbidextrousSofa.Branches.Batch1
import AmbidextrousSofa.Branches.Batch2
import AmbidextrousSofa.Branches.Batch3
import AmbidextrousSofa.Branches.Batch4
import AmbidextrousSofa.Branches.Batch5
import AmbidextrousSofa.Branches.Batch6

namespace AmbidextrousSofa.IntegerChecks
open Radix

def roots : List (Nat × Branches rows) := [(2,Case02.tree), (3,Case03.tree), (4,Case04.tree), (5,Case05.tree), (6,Case06.tree), (7,Case07.tree), (10,Case10.tree), (11,Case11.tree), (12,Case12.tree), (13,Case13.tree), (14,Case14.tree), (15,Case15.tree), (16,Case16.tree), (17,Case17.tree), (18,Case18.tree), (19,Case19.tree), (20,Case20.tree), (21,Case21.tree), (22,Case22.tree), (23,Case23.tree), (24,Case24.tree), (25,Case25.tree), (26,Case26.tree), (27,Case27.tree), (28,Case28.tree), (29,Case29.tree), (30,Case30.tree), (31,Case31.tree), (32,Case32.tree), (33,Case33.tree), (34,Case34.tree), (35,Case35.tree), (36,Case36.tree), (37,Case37.tree), (38,Case38.tree), (39,Case39.tree), (40,Case40.tree), (41,Case41.tree), (42,Case42.tree), (43,Case43.tree), (44,Case44.tree), (45,Case45.tree), (46,Case46.tree), (47,Case47.tree), (48,Case48.tree), (49,Case49.tree), (50,Case50.tree), (51,Case51.tree), (52,Case52.tree), (53,Case53.tree), (54,Case54.tree), (55,Case55.tree), (56,Case56.tree), (57,Case57.tree), (58,Case58.tree), (59,Case59.tree), (60,Case60.tree), (61,Case61.tree), (62,Case62.tree), (63,Case63.tree), (64,Case64.tree)]

theorem regions : roots.map Prod.fst=((List.range 64).filter (fun k => max (k/8) (k%8) ≥ 2))++[64] := by decide +kernel
theorem treeCount : roots.length=61 := rfl
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem leafCount : (roots.map (fun p => p.2.size.1)).sum=110 := by decide +kernel
theorem orderedRecords : roots.foldlM (fun k p => p.2.scan k) 0=some 9266 := by decide +kernel

theorem roots_inconsistent (r : Nat) (t : Branches rows) (_ : (r,t) ∈ roots) (v : Nat → ℝ) : ¬t.realized v := t.inconsistent v

end AmbidextrousSofa.IntegerChecks
