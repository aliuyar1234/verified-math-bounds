import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source405 : OrdinarySource := .rule 15 10922 (.cyclic d4451 d4455 d4456 d3812 d3810 #[[1],[0,1]] #[[0,1],[0]])
theorem checked405 : source405.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source406 : OrdinarySource := .rule 25 11184810 (.cyclic d4461 d4465 d4469 d4471 d3249 #[[1],[0,1]] #[[0,1],[0]])
theorem checked406 : source406.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source407 : OrdinarySource := .rule 8 170 (.cyclic d4474 d4477 d3841 d4478 d4479 #[[1],[0,1]] #[[0,1],[0]])
theorem checked407 : source407.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source408 : OrdinarySource := .rule 65 12297829382473034410 (.cyclic d4489 d4490 d4500 d4506 d4512 #[[7],[0,1,7],[0,2,7],[0,3,7],[0,4,7],[0,5,7],[0,6,7],[0,7]] #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7],[0]])
theorem checked408 : source408.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source409 : OrdinarySource := .rule 6 42 (.cyclic d4517 d4521 d4525 d4526 d4529 #[[3],[0,1,3],[0,3],[2]] #[[0,2],[1,2],[3],[0]])
theorem checked409 : source409.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
