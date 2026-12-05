import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source530 : OrdinarySource := .rule 16 0 (.add (.cond ⟨#[65535], #[], 1, 0, #[], []⟩ d5279 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked530 : source530.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source531 : OrdinarySource := .rule 26 0 (.add (.cond ⟨#[67108863], #[], 1, 0, #[], []⟩ d5280 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked531 : source531.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source532 : OrdinarySource := .rule 23 0 (.add (.cond ⟨#[8388607], #[], 1, 0, #[], []⟩ d5281 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked532 : source532.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source533 : OrdinarySource := .rule 7 0 (.add (.cond ⟨#[99,18,10,6], #[], 1, 0, #[], []⟩ d5282 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked533 : source533.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source534 : OrdinarySource := .rule 36 0 (.sub ⟨#[68719472880,3840,15], #[68719476480,240,15], #[68719476720,15], #[68719472640,3840,240,15], #[[0,1],[2]], #[[0,1],[2]], #[[1],[1],[0,1],[2]], #[[0],[],[0],[]]⟩ d5287 d5291 d5293 d5296)
theorem checked534 : source534.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
