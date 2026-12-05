import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1245 : OrdinarySource := .rule 10 0 (.cond ⟨#[531,275,147,83,48,11,7], #[531,275,147,83,48,12], 259, 0, #[[0],[1],[2],[3],[4],[5,6]], []⟩ d10811 d10820)
theorem checked1245 : source1245.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1246 : OrdinarySource := .rule 10 0 (.revcond ⟨#[512,256,128,64,35,19,11,7], #[519,263,135,71,36,20,12], 16, 0, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], []⟩ d10771 d10824 d10768 d10821)
theorem checked1246 : source1246.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1247 : OrdinarySource := .rule 24 0 (.cond ⟨#[8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2049,1025,513,257,129,65,33,17,9,5,3], #[8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2052,1028,516,260,132,68,36,20,12,3], 4097, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11,20],[12,20],[13,20],[14,20],[15,20],[16,20],[17,20],[18,20],[19,20],[21]], []⟩ d565 d10834)
theorem checked1247 : source1247.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1248 : OrdinarySource := .rule 17 0 (.cond ⟨#[126976,2048,1024,512,256,128,64,32,16,8,4,2,1], #[131071], 65535, 0, #[[0,1,2,3,4,5,6,7,8,9,10,11,12]], []⟩ d10847 d9811)
theorem checked1248 : source1248.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1249 : OrdinarySource := .rule 8 0 (.revcond ⟨#[160,94], #[254], 31, 0, #[[0,1]], []⟩ d10855 d10856 d10852 d10858)
theorem checked1249 : source1249.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
