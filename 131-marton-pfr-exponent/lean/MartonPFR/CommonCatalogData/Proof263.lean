import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1315 : OrdinarySource := .rule 14 0 (.revcond ⟨#[8193,4097,2049,1025,513,257,129,65,33,17,13], #[8193,4097,2049,1025,513,257,129,65,33,17], 2, 13, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], [10]⟩ d11345 d11346 d11344 d11349)
theorem checked1315 : source1315.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1316 : OrdinarySource := .rule 9 0 (.revcond ⟨#[128,96,31], #[159,127], 256, 31, #[[0,2],[1,2]], [2]⟩ d11354 d11355 d11353 d11358)
theorem checked1316 : source1316.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1317 : OrdinarySource := .rule 12 0 (.revcond ⟨#[3599,255], #[255], 256, 3599, #[[1]], [0]⟩ d11362 d11363 d11361 d11364)
theorem checked1317 : source1317.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1318 : OrdinarySource := .rule 12 0 (.revcond ⟨#[3584,147,83,51,10,6], #[147,83,51,10,6], 259, 3584, #[[1],[2],[3],[4],[5]], [0]⟩ d11372 d11373 d11369 d11375)
theorem checked1318 : source1318.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1319 : OrdinarySource := .rule 14 0 (.revcond ⟨#[8193,4097,2049,1025,513,256,97,17,9,5,3], #[8193,4097,2049,1025,513,97,17,9,5,3], 129, 256, #[[0],[1],[2],[3],[4],[6],[7],[8],[9],[10]], [5]⟩ d11383 d11384 d11380 d11386)
theorem checked1319 : source1319.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
