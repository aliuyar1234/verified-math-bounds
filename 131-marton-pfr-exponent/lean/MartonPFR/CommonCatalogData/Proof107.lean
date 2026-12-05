import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source535 : OrdinarySource := .rule 10 0 (.revcond ⟨#[1022,1], #[1023], 255, 0, #[[0,1]], []⟩ d5306 d5307 d5302 d5310)
theorem checked535 : source535.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source536 : OrdinarySource := .rule 11 0 (.revcond ⟨#[1024,512,256,128,64,32,16,8,4,2], #[1026,514,258,130,66,34,18,10,6], 3, 0, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]], []⟩ d5312 d22 d5311 d28)
theorem checked536 : source536.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source537 : OrdinarySource := .rule 31 0 (.revcond ⟨#[1073741824,536870912,268435456,134217728,67108864,33554432,33554431], #[2147483647], 1, 0, #[[0,1,2,3,4,5,6]], []⟩ d5324 d5268 d5321 d5328)
theorem checked537 : source537.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source538 : OrdinarySource := .rule 7 0 (.revcond ⟨#[124,2], #[126], 15, 0, #[[0,1]], []⟩ d5336 d4206 d5333 d4205)
theorem checked538 : source538.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source539 : OrdinarySource := .rule 14 0 (.revcond ⟨#[12593,2304,1280,768,113,9,5,3], #[2304,1280,768,113,9,5,3], 177, 0, #[[1],[2],[3],[4],[5],[6],[7]], []⟩ d5087 d4793 d5090 d4790)
theorem checked539 : source539.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
