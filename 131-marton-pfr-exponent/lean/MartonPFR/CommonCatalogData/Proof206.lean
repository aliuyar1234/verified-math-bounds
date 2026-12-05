import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1030 : OrdinarySource := .rule 12 0 (.revcond ⟨#[2050,1026,514,258,130,66,34,18,10,6], #[2056,1032,520,264,136,72,40,24,6], 3, 258, #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8],[9]], [3]⟩ d1264 d9335 d1267 d9332)
theorem checked1030 : source1030.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1031 : OrdinarySource := .rule 5 0 (.cond ⟨#[17,12,3], #[29,3], 8, 0, #[[0,1],[2]], []⟩ d9344 d9345)
theorem checked1031 : source1031.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1032 : OrdinarySource := .rule 7 0 (.cond ⟨#[88,56,5,2], #[88,56,7], 25, 0, #[[0],[1],[2,3]], []⟩ d9352 d6754)
theorem checked1032 : source1032.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1033 : OrdinarySource := .rule 10 0 (.revcond ⟨#[10,6], #[], 1011, 10, #[], [0]⟩ d9174 d9353 d9176 d9355)
theorem checked1033 : source1033.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1034 : OrdinarySource := .rule 15 0 (.revcond ⟨#[16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[16392,8200,4104,2056,1032,520,264,136,72,40,24,6], 3, 16386, #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11],[12]], [0]⟩ d5036 d9359 d5038 d9356)
theorem checked1034 : source1034.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
