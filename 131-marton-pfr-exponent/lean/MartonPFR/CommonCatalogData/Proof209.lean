import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1045 : OrdinarySource := .rule 5 0 (.cond ⟨#[28,2,1], #[29,3], 13, 0, #[[0,2],[1,2]], []⟩ d9443 d9444)
theorem checked1045 : source1045.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1046 : OrdinarySource := .rule 8 0 (.revcond ⟨#[112,8,4,3], #[115,11,7], 128, 3, #[[0,3],[1,3],[2,3]], [3]⟩ d9452 d9453 d9451 d9456)
theorem checked1046 : source1046.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1047 : OrdinarySource := .rule 9 0 (.revcond ⟨#[130,98,30,1], #[131,99,31], 259, 0, #[[0,3],[1,3],[2,3]], []⟩ d9464 d848 d9461 d851)
theorem checked1047 : source1047.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1048 : OrdinarySource := .rule 24 0 (.sub ⟨#[16777214,1], #[16777209,6], #[16777215], #[16777208,6,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d4704 d9465 d4705 d9467)
theorem checked1048 : source1048.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1049 : OrdinarySource := .rule 31 0 (.revcond ⟨#[1073741824,536870912,268435456,134217728,134217727], #[2147483647], 1, 0, #[[0,1,2,3,4]], []⟩ d9479 d5268 d9476 d5328)
theorem checked1049 : source1049.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
