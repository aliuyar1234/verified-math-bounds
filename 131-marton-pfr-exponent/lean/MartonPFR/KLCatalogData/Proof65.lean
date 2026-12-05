import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source325 : KLSource := .elementary (.bridge ⟨#[503,15], #[503,15], #[], 7, 8, #[[0],[1]], #[], [1]⟩ d3438 d4027 d4028 d4029)
theorem checked325 : source325.check meanings = true := by decide +kernel

def source326 : KLSource := .elementary (.bridge ⟨#[507,6], #[507,6], #[], 1, 1, #[[0],[1]], #[], []⟩ d3261 d4030 d4031 d3266)
theorem checked326 : source326.check meanings = true := by decide +kernel

def source327 : KLSource := .elementary (.bridge ⟨#[1025,513,97,17,9,5,3], #[1025,513,97,17,9,5,3], #[1025,513,17,9,5,3], 385, 385, #[[0],[1],[2],[3],[4],[5],[6]], #[[0],[1],[3],[4],[5],[6]], []⟩ d263 d3787 d4034 d1378)
theorem checked327 : source327.check meanings = true := by decide +kernel

def source328 : KLSource := .elementary (.bridge ⟨#[144,76,48,2,1], #[144,76,48,2,1], #[144,77,48,3], 29, 29, #[[0],[1],[2],[3],[4]], #[[0],[1,4],[2],[3,4]], []⟩ d4045 d777 d2288 d4042)
theorem checked328 : source328.check meanings = true := by decide +kernel

def source329 : KLSource := .elementary (.bridge ⟨#[2051,1027,515,387,96,19,11,7], #[2051,1027,515,387,96,19,11,7], #[1027,515,387,19,11,7], 35, 35, #[[0],[1],[2],[3],[4],[5],[6],[7]], #[[1],[2],[3],[5],[6],[7]], []⟩ d1483 d4046 d4049 d1491)
theorem checked329 : source329.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
