import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1290 : OrdinarySource := .rule 18 0 (.bridge ⟨#[131073,8193,4097,2049,257,129,65,33,17,9,4,3], #[131073,8193,4097,2049,257,129,65,33,17,9,3], #[47,31], 1, 1, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[11]], #[[7,9,10,11],[8,9,10,11]], []⟩ d11135 d11136 d11143 d11146)
theorem checked1290 : source1290.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1291 : OrdinarySource := .rule 6 0 (.revcond ⟨#[39,12], #[39], 20, 12, #[[0]], [1]⟩ d11147 d11153 d11156 d11150)
theorem checked1291 : source1291.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1292 : OrdinarySource := .rule 24 0 (.cond ⟨#[8388608,4194304,2097152,1048576,524288,262144,131072,65536,65535], #[16777215], 1, 0, #[[0,1,2,3,4,5,6,7,8]], []⟩ d11170 d5265)
theorem checked1292 : source1292.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1293 : OrdinarySource := .rule 13 0 (.revcond ⟨#[2048,1536,256,128,64,32,16,8,4,2,1], #[2049,1537,257,129,65,33,17,9,5,3], 4096, 1, #[[0,10],[1,10],[2,10],[3,10],[4,10],[5,10],[6,10],[7,10],[8,10],[9,10]], [10]⟩ d11176 d10421 d11175 d10436)
theorem checked1293 : source1293.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1294 : OrdinarySource := .rule 9 0 (.revcond ⟨#[258,130,98,18,10,6], #[352,224,18,10,6], 3, 258, #[[0,2],[1,2],[3],[4],[5]], [0]⟩ d11177 d11185 d11188 d11182)
theorem checked1294 : source1294.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
