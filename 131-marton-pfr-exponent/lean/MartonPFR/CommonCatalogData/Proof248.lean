import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1240 : OrdinarySource := .rule 5 0 (.revcond ⟨#[18,10,6], #[10,6], 3, 0, #[[1],[2]], []⟩ d666 d10763 d669 d10765)
theorem checked1240 : source1240.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1241 : OrdinarySource := .rule 8 0 (.revcond ⟨#[254,1], #[255], 3, 0, #[[0,1]], []⟩ d10767 d9094 d10766 d9095)
theorem checked1241 : source1241.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1242 : OrdinarySource := .rule 10 0 (.cond ⟨#[512,256,128,64,35,19,11,7], #[519,263,135,71,35,19,12], 16, 512, #[[0,7],[1,7],[2,7],[3,7],[4],[5],[6,7]], [0]⟩ d10771 d10778)
theorem checked1242 : source1242.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1243 : OrdinarySource := .rule 10 0 (.cond ⟨#[512,256,135,71,39,23,12], #[512,256,144,80,48,12], 67, 135, #[[0],[1],[2,5],[3,5],[4,5],[6]], [2]⟩ d10787 d10795)
theorem checked1243 : source1243.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1244 : OrdinarySource := .rule 10 0 (.cond ⟨#[516,260,132,68,36,20,12,3], #[519,263,135,71,36,20,12], 256, 0, #[[0,7],[1,7],[2,7],[3,7],[4],[5],[6]], []⟩ d10799 d10803)
theorem checked1244 : source1244.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
