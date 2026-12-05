import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source490 : OrdinarySource := .rule 8 0 (.revcond ⟨#[240,14], #[254], 1, 14, #[[0,1]], [1]⟩ d5042 d5043 d5041 d5045)
theorem checked490 : source490.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source491 : OrdinarySource := .rule 5 0 (.revcond ⟨#[24,6], #[30], 1, 6, #[[0,1]], [1]⟩ d5051 d5052 d5050 d5054)
theorem checked491 : source491.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source492 : OrdinarySource := .rule 10 0 (.revcond ⟨#[512,256,128,64,32,16,8,4], #[516,260,132,68,36,20,12], 1, 4, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], [7]⟩ d5060 d476 d5059 d5063)
theorem checked492 : source492.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source493 : OrdinarySource := .rule 13 0 (.revcond ⟨#[7168,512,448,32], #[7200,544,480], 1, 32, #[[0,3],[1,3],[2,3]], [3]⟩ d5073 d5074 d5072 d5077)
theorem checked493 : source493.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source494 : OrdinarySource := .rule 14 0 (.revcond ⟨#[12544,2304,1280,768,64,49,9,5,3], #[12593,2304,1280,768,113,9,5,3], 128, 49, #[[0,5],[1],[2],[3],[4,5],[6],[7],[8]], [5]⟩ d5086 d5087 d5084 d5090)
theorem checked494 : source494.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
