import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source40 : OrdinarySource := .rule 9 0 (.cond ⟨#[271,255], #[], 256, 0, #[], []⟩ d367 d356)
theorem checked40 : source40.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source41 : OrdinarySource := .rule 5 0 (.cond ⟨#[28,3], #[3], 5, 0, #[[1]], []⟩ d368 d369)
theorem checked41 : source41.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source42 : OrdinarySource := .rule 5 0 (.cond ⟨#[29], #[], 1, 0, #[], []⟩ d370 d56)
theorem checked42 : source42.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source43 : OrdinarySource := .rule 12 0 (.cond ⟨#[3072,1023], #[3072], 1535, 1023, #[[0]], [1]⟩ d371 d372)
theorem checked43 : source43.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source44 : OrdinarySource := .rule 12 0 (.cond ⟨#[3072,1023], #[4095], 255, 3072, #[[0,1]], [0]⟩ d383 d390)
theorem checked44 : source44.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
