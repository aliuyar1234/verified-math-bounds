import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1375 : OrdinarySource := .rule 9 0 (.revcond ⟨#[185,121,5,3], #[185,121], 313, 0, #[[0],[1]], []⟩ d5139 d11761 d5142 d11764)
theorem checked1375 : source1375.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1376 : OrdinarySource := .rule 10 0 (.revcond ⟨#[264,136,72,40,24,4,2,1], #[271,143,79,47,31], 527, 0, #[[0,5,6,7],[1,5,6,7],[2,5,6,7],[3,5,6,7],[4,5,6,7]], []⟩ d11773 d6826 d11770 d6829)
theorem checked1376 : source1376.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1377 : OrdinarySource := .rule 13 0 (.revcond ⟨#[4098,2050,1026,514,258,130,66,34,18,10,6], #[4224,2176,1152,640,384,66,34,18,10,6], 3, 0, #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8],[9],[10]], []⟩ d7350 d11776 d7349 d10261)
theorem checked1377 : source1377.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1378 : OrdinarySource := .rule 5 0 (.cond ⟨#[29,2], #[31], 1, 0, #[[0,1]], []⟩ d11782 d409)
theorem checked1378 : source1378.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1379 : OrdinarySource := .rule 11 0 (.revcond ⟨#[512,448,56,7], #[519,455,63], 1024, 7, #[[0,3],[1,3],[2,3]], [3]⟩ d11791 d11792 d11789 d11795)
theorem checked1379 : source1379.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
