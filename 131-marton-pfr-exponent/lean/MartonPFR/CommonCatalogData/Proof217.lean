import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1085 : OrdinarySource := .rule 16 0 (.cond ⟨#[65529,4,2], #[65535], 1, 0, #[[0,1,2]], []⟩ d7089 d5279)
theorem checked1085 : source1085.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1086 : OrdinarySource := .rule 17 0 (.cond ⟨#[122895,7695,271,255], #[123136], 15, 122895, #[[0,2]], [0]⟩ d4782 d9765)
theorem checked1086 : source1086.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1087 : OrdinarySource := .rule 14 0 (.revcond ⟨#[16381,2], #[16383], 1, 0, #[[0,1]], []⟩ d9769 d5264 d9766 d9770)
theorem checked1087 : source1087.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1088 : OrdinarySource := .rule 31 0 (.revcond ⟨#[2147483641,4,2], #[2147483647], 1, 0, #[[0,1,2]], []⟩ d8319 d5268 d8315 d5328)
theorem checked1088 : source1088.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1089 : OrdinarySource := .rule 14 0 (.revcond ⟨#[8192,4096,3072,1023], #[11264,7168,1023], 511, 3072, #[[0,2],[1,2],[3]], [2]⟩ d9777 d9778 d9774 d9781)
theorem checked1089 : source1089.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
