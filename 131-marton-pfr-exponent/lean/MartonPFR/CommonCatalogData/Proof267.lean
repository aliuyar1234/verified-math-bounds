import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1335 : OrdinarySource := .rule 17 0 (.revcond ⟨#[8193,4097,2049,1025,513,256,97,17,9,5,3], #[8193,4097,2049,1025,513,97,17,9,5,3], 115073, 0, #[[0],[1],[2],[3],[4],[6],[7],[8],[9],[10]], []⟩ d11517 d11518 d11514 d11519)
theorem checked1335 : source1335.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1336 : OrdinarySource := .rule 14 0 (.revcond ⟨#[8193,4097,2049,1025,513,257,129,65,33,17], #[8208,4112,2064,1040,528,272,144,80,48], 15, 0, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]], []⟩ d11346 d11523 d11349 d11522)
theorem checked1336 : source1336.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1337 : OrdinarySource := .rule 14 0 (.revcond ⟨#[8195,4099,2051,1027,771,192,35,19,11,7], #[8196,4100,2052,1028,772,192,36,20,12], 67, 199, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5],[6,9],[7,9],[8,9]], [5, 9]⟩ d7145 d11530 d7148 d11527)
theorem checked1337 : source1337.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1338 : OrdinarySource := .rule 14 0 (.revcond ⟨#[8703,4607,3583,1023], #[8704,4608,3584], 511, 4607, #[[0,3],[1,3],[2,3]], [1]⟩ d11317 d11536 d11537 d11533)
theorem checked1338 : source1338.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1339 : OrdinarySource := .rule 14 0 (.cond ⟨#[8192,4096,2048,1024,512,96,16,8,4,2,1], #[8193,4097,2049,1025,513,97,17,9,5,3], 384, 1, #[[0,10],[1,10],[2,10],[3,10],[4,10],[5,10],[6,10],[7,10],[8,10],[9,10]], [10]⟩ d11550 d11384)
theorem checked1339 : source1339.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
