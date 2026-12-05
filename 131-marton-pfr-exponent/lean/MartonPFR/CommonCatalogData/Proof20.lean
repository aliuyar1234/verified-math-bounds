import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source100 : OrdinarySource := .rule 19 0 (.revcond ⟨#[495104,20480,12288], #[20480,12288], 4607, 495104, #[[1],[2]], [0]⟩ d1069 d1070 d1066 d1072)
theorem checked100 : source100.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source101 : OrdinarySource := .rule 28 0 (.revcond ⟨#[251658240,15728640,983040,61440,3840,255], #[251662080,15732480,986880,65280,255], 15, 3840, #[[0,4],[1,4],[2,4],[3,4],[5]], [4]⟩ d1092 d1093 d1089 d1097)
theorem checked101 : source101.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source102 : OrdinarySource := .rule 32 0 (.revcond ⟨#[4294901760,65280,255], #[4294901760,65535], 16711680, 255, #[[0],[1,2]], [2]⟩ d1110 d1111 d1107 d1115)
theorem checked102 : source102.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source103 : OrdinarySource := .rule 6 0 (.add (.cond ⟨#[33,17,9,5,3], #[], 1, 0, #[], []⟩ d1116 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked103 : source103.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source104 : OrdinarySource := .rule 6 0 (.add (.cond ⟨#[46,30], #[], 2, 0, #[], []⟩ d1117 d831) (.revcond ⟨#[], #[], 2, 0, #[], []⟩ d831 d831 d830 d830))
theorem checked104 : source104.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
