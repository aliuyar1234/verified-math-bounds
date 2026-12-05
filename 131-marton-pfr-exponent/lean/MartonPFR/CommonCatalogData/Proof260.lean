import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1300 : OrdinarySource := .rule 11 0 (.cond ⟨#[1030,518,390,64,38,22,14,1], #[1031,519,455,39,23,15], 7, 0, #[[0,7],[1,7],[2,3,7],[4,7],[5,7],[6,7]], []⟩ d11236 d11237)
theorem checked1300 : source1300.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1301 : OrdinarySource := .rule 11 0 (.cond ⟨#[1031,519,455,39,23,15], #[1472], 7, 1031, #[[0,2]], [0]⟩ d11237 d11244)
theorem checked1301 : source1301.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1302 : OrdinarySource := .rule 24 0 (.cond ⟨#[15728640,1048575], #[16777215], 262143, 15728640, #[[0,1]], [0]⟩ d11252 d11258)
theorem checked1302 : source1302.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1303 : OrdinarySource := .rule 17 0 (.cond ⟨#[2048,1536,256,128,64,32,16,8,4,2,1], #[2049,1537,257,129,65,33,17,9,5,3], 126977, 0, #[[0,10],[1,10],[2,10],[3,10],[4,10],[5,10],[6,10],[7,10],[8,10],[9,10]], []⟩ d11268 d11269)
theorem checked1303 : source1303.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1304 : OrdinarySource := .rule 13 0 (.cond ⟨#[2049,1537,257,129,65,33,17,9,5,3], #[1537,257,129,65,33,17,9,5,3], 4097, 0, #[[1],[2],[3],[4],[5],[6],[7],[8],[9]], []⟩ d10421 d11270)
theorem checked1304 : source1304.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
