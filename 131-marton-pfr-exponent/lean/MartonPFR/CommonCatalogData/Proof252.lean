import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1260 : OrdinarySource := .rule 4 0 (.bridge ⟨#[3], #[], #[3], 14, 13, #[], #[[0]], [0]⟩ d9004 d10924 d9007 d10926)
theorem checked1260 : source1260.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1261 : OrdinarySource := .rule 6 0 (.revcond ⟨#[32,16,8], #[40,24], 7, 8, #[[0,2],[1,2]], [2]⟩ d10930 d10931 d10927 d10932)
theorem checked1261 : source1261.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1262 : OrdinarySource := .rule 9 0 (.revcond ⟨#[131,99,19,11,7], #[131,19,11,7], 259, 0, #[[0],[2],[3],[4]], []⟩ d9525 d10933 d9528 d10936)
theorem checked1262 : source1262.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1263 : OrdinarySource := .rule 6 0 (.revcond ⟨#[5,3], #[3], 57, 5, #[[1]], [0]⟩ d10937 d10941 d10942 d10938)
theorem checked1263 : source1263.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1264 : OrdinarySource := .rule 10 0 (.revcond ⟨#[516,260,132,68,32,16,12], #[532,276,148,84,48,12], 3, 516, #[[0,5],[1,5],[2,5],[3,5],[4,5],[6]], [0]⟩ d10949 d10954 d10948 d10951)
theorem checked1264 : source1264.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
