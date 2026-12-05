import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source330 : KLSource := .elementary (.bridge ⟨#[2051,1027,515,387,96,19,11,7], #[2051,1027,515,387,96,19,11,7], #[2051,1027,515,19,11,7], 35, 35, #[[0],[1],[2],[3],[4],[5],[6],[7]], #[[0],[1],[2],[5],[6],[7]], []⟩ d1483 d4050 d4053 d1491)
theorem checked330 : source330.check meanings = true := by decide +kernel

def source331 : KLSource := .elementary (.bridge ⟨#[24576,8191], #[24576,8191], #[32767], 4095, 28671, #[[0],[1]], #[[0,1]], [0]⟩ d4061 d4067 d4064 d4068)
theorem checked331 : source331.check meanings = true := by decide +kernel

def source332 : KLSource := .elementary (.bridge ⟨#[48,9,7], #[48,9,7], #[55,9], 17, 17, #[[0],[1],[2]], #[[0,2],[1]], []⟩ d2874 d4069 d4073 d2873)
theorem checked332 : source332.check meanings = true := by decide +kernel

def source333 : KLSource := .elementary (.bridge ⟨#[8193,2049,513,257,129,65,33,17,9,5,3], #[8193,2049,513,257,129,65,33,17,9,5,3], #[65,33,17,9,5,3], 1, 1, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], #[[5],[6],[7],[8],[9],[10]], []⟩ d4074 d4075 d4084 d4099)
theorem checked333 : source333.check meanings = true := by decide +kernel

def source334 : KLSource := .elementary (.bridge ⟨#[8193,4097,2049,1025,513,385,97,17,9,5,3], #[8193,4097,2049,1025,513,385,97,17,9,5,3], #[8193,4097,2049,1025,513,97,17,9,5,3], 64, 64, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], #[[0],[1],[2],[3],[4],[6],[7],[8],[9],[10]], []⟩ d3877 d3883 d3880 d3874)
theorem checked334 : source334.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
