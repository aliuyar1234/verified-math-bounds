import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1200 : OrdinarySource := .rule 10 0 (.revcond ⟨#[36,20,12], #[40,24], 967, 12, #[[0,2],[1,2]], [2]⟩ d10440 d10441 d10442 d10445)
theorem checked1200 : source1200.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1201 : OrdinarySource := .rule 7 0 (.revcond ⟨#[38,25], #[63], 65, 0, #[[0,1]], []⟩ d10452 d7956 d10449 d7958)
theorem checked1201 : source1201.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1202 : OrdinarySource := .rule 15 0 (.revcond ⟨#[4608,2560,1536,241,9,5,3], #[4608,2560,1536,9,5,3], 25457, 0, #[[0],[1],[2],[4],[5],[6]], []⟩ d10453 d10454 d10459 d10463)
theorem checked1202 : source1202.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1203 : OrdinarySource := .rule 7 0 (.revcond ⟨#[66,34,18,10,6], #[80,48,10,6], 3, 0, #[[0,2],[1,2],[3],[4]], []⟩ d1803 d10469 d1802 d10466)
theorem checked1203 : source1203.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1204 : OrdinarySource := .rule 15 0 (.revcond ⟨#[8192,4096,2048,1024,512,128,80,32,8,4,2,1], #[4608,2560,1536,241,9,5,3], 25457, 0, #[[1,4],[2,4],[3,4],[5,6,7,11],[8,11],[9,11],[10,11]], []⟩ d10485 d10453 d10482 d10459)
theorem checked1204 : source1204.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
