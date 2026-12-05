import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1020 : OrdinarySource := .rule 14 0 (.cond ⟨#[12288,3073,769,129,65,33,17,9,5,3], #[12288,769,129,65,33,17,9,5,3], 4097, 0, #[[0],[2],[3],[4],[5],[6],[7],[8],[9]], []⟩ d9283 d9284)
theorem checked1020 : source1020.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1021 : OrdinarySource := .rule 12 0 (.cond ⟨#[3072,769,129,65,33,17,9,5,3], #[769,129,65,33,17,9,5,3], 1025, 0, #[[1],[2],[3],[4],[5],[6],[7],[8]], []⟩ d9285 d9286)
theorem checked1021 : source1021.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1022 : OrdinarySource := .rule 11 0 (.sub ⟨#[1087,575,447,127], #[1024,512,256,128,64], #[1088,576,448], #[1024,512,256,128,64,63], #[[0,3],[1,3],[2,3]], #[[0,4],[1,4],[2,3,4]], #[[],[0,1],[],[0,2],[0,3],[0]], #[[0],[0],[2],[0,2],[0],[0]]⟩ d9287 d622 d4847 d9291)
theorem checked1022 : source1022.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1023 : OrdinarySource := .rule 7 0 (.revcond ⟨#[120,4,2], #[126], 15, 0, #[[0,1,2]], []⟩ d9298 d4206 d9295 d4205)
theorem checked1023 : source1023.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1024 : OrdinarySource := .rule 11 0 (.revcond ⟨#[1408,896,127], #[1536,127], 447, 896, #[[0,1],[2]], [1]⟩ d4846 d9299 d9302 d9305)
theorem checked1024 : source1024.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
