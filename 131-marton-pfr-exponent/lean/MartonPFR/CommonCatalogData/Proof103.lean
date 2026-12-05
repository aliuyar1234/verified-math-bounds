import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source515 : OrdinarySource := .rule 14 0 (.add (.cond ⟨#[16383], #[], 1, 0, #[], []⟩ d5264 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked515 : source515.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source516 : OrdinarySource := .rule 24 0 (.add (.cond ⟨#[16777215], #[], 1, 0, #[], []⟩ d5265 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked516 : source516.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source517 : OrdinarySource := .rule 11 0 (.add (.cond ⟨#[2047], #[], 1, 0, #[], []⟩ d5266 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked517 : source517.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source518 : OrdinarySource := .rule 21 0 (.add (.cond ⟨#[2097151], #[], 1, 0, #[], []⟩ d5267 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked518 : source518.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source519 : OrdinarySource := .rule 31 0 (.add (.cond ⟨#[2147483647], #[], 1, 0, #[], []⟩ d5268 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked519 : source519.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
