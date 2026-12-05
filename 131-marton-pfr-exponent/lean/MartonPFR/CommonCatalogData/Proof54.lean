import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source270 : OrdinarySource := .rule 12 2730 (.cond ⟨#[1025,513,257,128,65,32,17,9,5,3], #[1025,673,257,65,17,9,5,3], 2049, 0, #[[0],[1,3,5],[2],[4],[6],[7],[8],[9]], []⟩ d3113 d3114)
theorem checked270 : source270.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source271 : OrdinarySource := .rule 11 682 (.cond ⟨#[1026,130,66,34,18,10,5], #[130,66,34,18,10,5], 3, 0, #[[1],[2],[3],[4],[5],[6]], []⟩ d3115 d3116)
theorem checked271 : source271.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source272 : OrdinarySource := .rule 16 43690 (.cond ⟨#[10753,129,65,33,17,9,5,3], #[129,65,33,17,9,5,3], 32769, 0, #[[1],[2],[3],[4],[5],[6],[7]], []⟩ d3117 d3118)
theorem checked272 : source272.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source273 : OrdinarySource := .rule 4 10 (.cond ⟨#[12,3], #[15], 10, 3, #[[0,1]], [1]⟩ d3126 d3134)
theorem checked273 : source273.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source274 : OrdinarySource := .rule 8 170 (.cond ⟨#[129,65,33,17,9,5,3], #[3], 1, 0, #[[6]], []⟩ d3135 d3136)
theorem checked274 : source274.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
