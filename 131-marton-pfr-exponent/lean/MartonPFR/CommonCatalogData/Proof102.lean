import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source510 : OrdinarySource := .rule 20 0 (.add (.cond ⟨#[1048575], #[], 1, 0, #[], []⟩ d5259 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked510 : source510.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source511 : OrdinarySource := .rule 30 0 (.add (.cond ⟨#[1073741823], #[], 1, 0, #[], []⟩ d5260 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked511 : source511.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source512 : OrdinarySource := .rule 7 0 (.add (.cond ⟨#[127], #[], 1, 0, #[], []⟩ d5261 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked512 : source512.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source513 : OrdinarySource := .rule 17 0 (.add (.cond ⟨#[131071], #[], 1, 0, #[], []⟩ d5262 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked513 : source513.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source514 : OrdinarySource := .rule 27 0 (.add (.cond ⟨#[134217727], #[], 1, 0, #[], []⟩ d5263 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked514 : source514.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
