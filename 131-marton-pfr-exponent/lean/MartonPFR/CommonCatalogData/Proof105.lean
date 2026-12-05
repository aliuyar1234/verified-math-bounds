import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source525 : OrdinarySource := .rule 32 0 (.add (.cond ⟨#[4294967295], #[], 1, 0, #[], []⟩ d5274 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked525 : source525.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source526 : OrdinarySource := .rule 6 0 (.add (.cond ⟨#[47,31], #[], 1, 0, #[], []⟩ d5275 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked526 : source526.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source527 : OrdinarySource := .rule 6 0 (.add (.cond ⟨#[51,10,6], #[], 1, 0, #[], []⟩ d5276 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked527 : source527.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source528 : OrdinarySource := .rule 19 0 (.add (.cond ⟨#[524287], #[], 1, 0, #[], []⟩ d5277 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked528 : source528.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source529 : OrdinarySource := .rule 29 0 (.add (.cond ⟨#[536870911], #[], 1, 0, #[], []⟩ d5278 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked529 : source529.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
