import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source255 : KLSource := .elementary (.bridge ⟨#[786432,245820,15423,1023], #[245820,15423,1023], #[1032252,15423,1023], 1, 1, #[[1],[2],[3]], #[[0,1],[2],[3]], []⟩ d3423 d3424 d3429 d3436)
theorem checked255 : source255.check meanings = true := by decide +kernel

def source256 : KLSource := .elementary (.bridge ⟨#[256,247,15], #[247,15], #[503,15], 7, 7, #[[1],[2]], #[[0,1],[2]], []⟩ d3437 d3438 d3444 d3449)
theorem checked256 : source256.check meanings = true := by decide +kernel

def source257 : KLSource := .elementary (.bridge ⟨#[256,249,3], #[249,3], #[505,3], 5, 5, #[[1],[2]], #[[0,1],[2]], []⟩ d3450 d3451 d3454 d3459)
theorem checked257 : source257.check meanings = true := by decide +kernel

def source258 : KLSource := .elementary (.bridge ⟨#[256,249,6], #[249,6], #[505,6], 3, 3, #[[1],[2]], #[[0,1],[2]], []⟩ d3460 d3461 d3465 d3469)
theorem checked258 : source258.check meanings = true := by decide +kernel

def source259 : KLSource := .elementary (.bridge ⟨#[32,25,6], #[25,6], #[57,6], 3, 3, #[[1],[2]], #[[0,1],[2]], []⟩ d3470 d3471 d3472 d3479)
theorem checked259 : source259.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
