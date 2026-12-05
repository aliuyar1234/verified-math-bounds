import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1305 : OrdinarySource := .rule 9 0 (.cond ⟨#[257,129,65,33,17,9,5,3], #[258,130,66,34,18,10,6], 256, 0, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], []⟩ d11273 d11277)
theorem checked1305 : source1305.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1306 : OrdinarySource := .rule 2 0 (.cond ⟨#[3], #[], 1, 0, #[], []⟩ d4348 d56)
theorem checked1306 : source1306.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1307 : OrdinarySource := .rule 11 0 (.cond ⟨#[513,257,129,65,17,9,5,3], #[513,257,129,65,9,5,3], 1057, 0, #[[0],[1],[2],[3],[5],[6],[7]], []⟩ d11278 d11279)
theorem checked1307 : source1307.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1308 : OrdinarySource := .rule 10 0 (.cond ⟨#[513,257,129,65,33,17,9,5,3], #[514,258,130,66,34,18,10,6], 512, 0, #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8]], []⟩ d11283 d11287)
theorem checked1308 : source1308.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1309 : OrdinarySource := .rule 10 0 (.cond ⟨#[514,258,130,66,32,18,10,6,1], #[515,259,131,99,19,11,7], 3, 0, #[[0,8],[1,8],[2,8],[3,4,8],[5,8],[6,8],[7,8]], []⟩ d11295 d11296)
theorem checked1309 : source1309.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
