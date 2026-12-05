import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source305 : OrdinarySource := .rule 17 43690 (.cond ⟨#[87380,1], #[87381], 20, 0, #[[0,1]], []⟩ d3415 d3416)
theorem checked305 : source305.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source306 : OrdinarySource := .rule 27 44739242 (.cond ⟨#[88096768,1392640,4117,1365], #[89456640,4117,1365], 16405, 0, #[[0,1],[2],[3]], []⟩ d3417 d3426)
theorem checked306 : source306.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source307 : OrdinarySource := .rule 4 10 (.cond ⟨#[9,3], #[], 1, 0, #[], []⟩ d3427 d56)
theorem checked307 : source307.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source308 : OrdinarySource := .rule 3 2 (.revcond ⟨#[4], #[], 1, 4, #[], [0]⟩ d3429 d3430 d3428 d3432)
theorem checked308 : source308.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source309 : OrdinarySource := .rule 4 10 (.revcond ⟨#[8,2], #[10], 1, 2, #[[0,1]], [1]⟩ d3436 d3102 d3435 d3439)
theorem checked309 : source309.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
