import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1195 : OrdinarySource := .rule 10 0 (.bridge ⟨#[512,256,128,64,32,16,8,4,2], #[514,258,130,66,34,18,10,6], #[], 3, 1, #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8]], #[], [8]⟩ d1788 d56 d1787 d10420)
theorem checked1195 : source1195.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1196 : OrdinarySource := .rule 13 0 (.cond ⟨#[2049,1537,257,129,65,33,17,9,5,3], #[2049,257,129,65,33,17,9,5,3], 4097, 0, #[[0],[2],[3],[4],[5],[6],[7],[8],[9]], []⟩ d10421 d10422)
theorem checked1196 : source1196.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1197 : OrdinarySource := .rule 12 0 (.revcond ⟨#[1025,769,129,65,33,17,9,5,3], #[769,129,65,33,17,9,5,3], 2049, 0, #[[1],[2],[3],[4],[5],[6],[7],[8]], []⟩ d6780 d10423 d6783 d10425)
theorem checked1197 : source1197.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1198 : OrdinarySource := .rule 7 0 (.revcond ⟨#[114,6,1], #[115,6], 10, 0, #[[0,2],[1]], []⟩ d10431 d10432 d10428 d10434)
theorem checked1198 : source1198.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1199 : OrdinarySource := .rule 13 0 (.revcond ⟨#[2049,1537,257,129,65,33,17,9,5,3], #[2064,1552,272,144,80,48], 4097, 17, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6]], [6]⟩ d10421 d10435 d10436 d10439)
theorem checked1199 : source1199.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
