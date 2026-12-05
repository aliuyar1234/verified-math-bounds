import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source520 : OrdinarySource := .rule 18 0 (.add (.cond ⟨#[262143], #[], 1, 0, #[], []⟩ d5269 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked520 : source520.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source521 : OrdinarySource := .rule 28 0 (.add (.cond ⟨#[268435455], #[], 1, 0, #[], []⟩ d5270 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked521 : source521.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source522 : OrdinarySource := .rule 15 0 (.add (.cond ⟨#[32767], #[], 1, 0, #[], []⟩ d5271 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked522 : source522.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source523 : OrdinarySource := .rule 25 0 (.add (.cond ⟨#[33554431], #[], 1, 0, #[], []⟩ d5272 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked523 : source523.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source524 : OrdinarySource := .rule 22 0 (.add (.cond ⟨#[4194303], #[], 1, 0, #[], []⟩ d5273 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked524 : source524.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
