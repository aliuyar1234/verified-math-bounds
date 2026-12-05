import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source415 : OrdinarySource := .rule 7 42 (.cyclic d4583 d4587 d4588 d3359 d3362 #[[0],[2],[1,2]] #[[0],[1,2],[1]])
theorem checked415 : source415.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source416 : OrdinarySource := .rule 24 11184810 (.cyclic d4589 d4590 d4593 d4594 d4596 #[[21],[0,1,21],[0,2,21],[0,3,21],[0,4,21],[5],[0,6,21],[7],[8],[0,9,21],[10],[0,11,21],[12],[0,13,21],[0,14,21],[0,15,21],[16],[0,21],[17],[18],[19],[20]] #[[0,17],[1,17],[2,17],[3,17],[4,17],[5],[6,17],[7],[8],[9,17],[10],[11,17],[12],[13,17],[14,17],[15,17],[16],[18],[19],[20],[21],[0]])
theorem checked416 : source416.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source417 : OrdinarySource := .rule 27 44739242 (.cyclic d4601 d4605 d4607 d4609 d3417 #[[3],[0,1,3],[0,3],[2]] #[[0,2],[1,2],[3],[0]])
theorem checked417 : source417.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source418 : OrdinarySource := .rule 47 46912496118442 (.cyclic d4614 d4618 d4619 d4620 d4621 #[[1],[0,1]] #[[0,1],[0]])
theorem checked418 : source418.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source419 : OrdinarySource := .rule 8 0 (.bridge ⟨#[146,82,50,10,6], #[], #[146,82,50,10,6], 3, 3, #[], #[[0],[1],[2],[3],[4]], []⟩ d4622 d4623 d4624 d4627)
theorem checked419 : source419.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
