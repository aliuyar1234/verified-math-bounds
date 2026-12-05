import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1320 : OrdinarySource := .rule 3 0 (.add (.cond ⟨#[5,3], #[], 1, 0, #[], []⟩ d4042 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked1320 : source1320.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1321 : OrdinarySource := .rule 12 0 (.revcond ⟨#[1025,513,256,129,65,33,17,9,5,3], #[1025,769,129,65,33,17,9,5,3], 2049, 0, #[[0],[1,2],[3],[4],[5],[6],[7],[8],[9]], []⟩ d11394 d6780 d11391 d6783)
theorem checked1321 : source1321.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1322 : OrdinarySource := .rule 12 0 (.revcond ⟨#[1039,527,271,143,79,47,31], #[768,143,79,47,31], 2063, 527, #[[1,2],[3],[4],[5],[6]], [1]⟩ d7887 d11402 d7890 d11399)
theorem checked1322 : source1322.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1323 : OrdinarySource := .rule 12 0 (.revcond ⟨#[147,83,51,10,6], #[160,96,10,6], 3843, 0, #[[0,2],[1,2],[3],[4]], []⟩ d11373 d11409 d11375 d11406)
theorem checked1323 : source1323.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1324 : OrdinarySource := .rule 24 0 (.revcond ⟨#[15728640,1048575], #[16777215], 262143, 15728640, #[[0,1]], [0]⟩ d11252 d11258 d11249 d11255)
theorem checked1324 : source1324.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
