import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1110 : OrdinarySource := .rule 13 0 (.cond ⟨#[4098,2050,1026,514,258,130,66,34,18,10,6], #[4098,2050,1026,514,258,130,66,18,10,6], 3, 0, #[[0],[1],[2],[3],[4],[5],[6],[8],[9],[10]], []⟩ d7350 d9911)
theorem checked1110 : source1110.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1111 : OrdinarySource := .rule 17 0 (.cond ⟨#[49152,1028,516,260,20,12], #[49152,1280,768,20,12], 96743, 0, #[[0],[1,3],[2,3],[4],[5]], []⟩ d9917 d9918)
theorem checked1111 : source1111.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1112 : OrdinarySource := .rule 9 0 (.cond ⟨#[510,1], #[511], 6, 0, #[[0,1]], []⟩ d9922 d9923)
theorem checked1112 : source1112.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1113 : OrdinarySource := .rule 10 0 (.revcond ⟨#[512,256,128], #[640,384], 127, 128, #[[0,2],[1,2]], [2]⟩ d9930 d9931 d9927 d9934)
theorem checked1113 : source1113.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1114 : OrdinarySource := .rule 15 0 (.revcond ⟨#[3], #[], 32764, 3, #[], [0]⟩ d9940 d5165 d9937 d5167)
theorem checked1114 : source1114.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
