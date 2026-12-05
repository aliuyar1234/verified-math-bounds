import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source250 : KLSource := .elementary (.bridge ⟨#[256,201,48,5,3], #[201,48,5,3], #[457,48,5,3], 24, 24, #[[1],[2],[3],[4]], #[[0,1],[2],[3],[4]], []⟩ d3370 d3371 d3376 d3383)
theorem checked250 : source250.check meanings = true := by decide +kernel

def source251 : KLSource := .elementary (.bridge ⟨#[6144,2045,3], #[2045,3], #[8189,3], 1, 1, #[[1],[2]], #[[0,1],[2]], []⟩ d3384 d3385 d3386 d3392)
theorem checked251 : source251.check meanings = true := by decide +kernel

def source252 : KLSource := .elementary (.bridge ⟨#[2049,1025,17,9,5,3], #[2049,1025,17,9,5,3], #[27,6], 1, 1, #[[0],[1],[2],[3],[4],[5]], #[[2,3,5],[4,5]], []⟩ d3393 d3394 d3398 d3406)
theorem checked252 : source252.check meanings = true := by decide +kernel

def source253 : KLSource := .elementary (.bridge ⟨#[2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], 5, 5, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19]], #[[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19]], []⟩ d3255 d3407 d3411 d3259)
theorem checked253 : source253.check meanings = true := by decide +kernel

def source254 : KLSource := .elementary (.bridge ⟨#[256,240,15], #[240,15], #[496,15], 23, 23, #[[1],[2]], #[[0,1],[2]], []⟩ d3412 d3413 d3416 d3422)
theorem checked254 : source254.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
