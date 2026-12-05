import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source320 : KLSource := .inverse ⟨1, 1, 1, 0, d3983, d3983, d3976, d3976, d3976⟩
theorem checked320 : source320.check meanings = true := by decide +kernel

def source321 : KLSource := .inverse ⟨1, 1, 1, 1, d4014, d4018, d3991, d4000, d4010⟩
theorem checked321 : source321.check meanings = true := by decide +kernel

def source322 : KLSource := .elementary (.bridge ⟨#[16760892,15423,1023], #[16760892,15423,1023], #[], 1, 1, #[[0],[1],[2]], #[], []⟩ d3571 d4019 d4021 d3575)
theorem checked322 : source322.check meanings = true := by decide +kernel

def source323 : KLSource := .elementary (.bridge ⟨#[2047], #[2047], #[], 1, 1, #[[0]], #[], []⟩ d3982 d4022 d4023 d3981)
theorem checked323 : source323.check meanings = true := by decide +kernel

def source324 : KLSource := .elementary (.bridge ⟨#[255], #[255], #[], 1, 1, #[[0]], #[], []⟩ d3666 d4024 d4026 d3669)
theorem checked324 : source324.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
