import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source270 : KLSource := .elementary (.bridge ⟨#[2048,2045,3], #[4093,3], #[2045,3], 1, 1, #[[0,1],[2]], #[[1],[2]], []⟩ d3565 d3566 d3568 d3569)
theorem checked270 : source270.check meanings = true := by decide +kernel

def source271 : KLSource := .elementary (.bridge ⟨#[12582912,4177980,15423,1023], #[4177980,15423,1023], #[16760892,15423,1023], 1, 1, #[[1],[2],[3]], #[[0,1],[2],[3]], []⟩ d3570 d3571 d3575 d3581)
theorem checked271 : source271.check meanings = true := by decide +kernel

def source272 : KLSource := .elementary (.bridge ⟨#[512,457,48,5,3], #[457,48,5,3], #[969,48,5,3], 24, 24, #[[1],[2],[3],[4]], #[[0,1],[2],[3],[4]], []⟩ d3582 d3583 d3587 d3593)
theorem checked272 : source272.check meanings = true := by decide +kernel

def source273 : KLSource := .elementary (.bridge ⟨#[512,505,3], #[505,3], #[1017,3], 5, 5, #[[1],[2]], #[[0,1],[2]], []⟩ d3594 d3595 d3598 d3603)
theorem checked273 : source273.check meanings = true := by decide +kernel

def source274 : KLSource := .elementary (.bridge ⟨#[512,505,6], #[505,6], #[1017,6], 3, 3, #[[1],[2]], #[[0,1],[2]], []⟩ d3604 d3605 d3609 d3613)
theorem checked274 : source274.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
