import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1325 : OrdinarySource := .rule 9 0 (.revcond ⟨#[159,127], #[159], 287, 0, #[[0]], []⟩ d11355 d11410 d11358 d11413)
theorem checked1325 : source1325.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1326 : OrdinarySource := .rule 14 0 (.revcond ⟨#[16321,62], #[16383], 1, 16321, #[[0,1]], [0]⟩ d11423 d10170 d11419 d10167)
theorem checked1326 : source1326.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1327 : OrdinarySource := .rule 16 0 (.revcond ⟨#[2048,1536,256,128,64,32,16,8,4,2,1], #[2049,1537,257,129,65,33,17,9,5,3], 61441, 0, #[[0,10],[1,10],[2,10],[3,10],[4,10],[5,10],[6,10],[7,10],[8,10],[9,10]], []⟩ d11434 d11435 d11431 d11438)
theorem checked1327 : source1327.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1328 : OrdinarySource := .rule 14 0 (.revcond ⟨#[256,192,56,7], #[263,199,63], 15879, 0, #[[0,3],[1,3],[2,3]], []⟩ d11448 d11449 d11445 d11452)
theorem checked1328 : source1328.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1329 : OrdinarySource := .rule 14 0 (.revcond ⟨#[263,199,63], #[199], 15879, 63, #[[1]], [2]⟩ d11449 d11459 d11452 d11456)
theorem checked1329 : source1329.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
