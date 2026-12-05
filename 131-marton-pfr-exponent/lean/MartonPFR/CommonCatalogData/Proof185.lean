import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source925 : OrdinarySource := .rule 11 0 (.cond ⟨#[2045,2], #[2047], 1, 0, #[[0,1]], []⟩ d8579 d5266)
theorem checked925 : source925.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source926 : OrdinarySource := .rule 15 0 (.cond ⟨#[24576,8191], #[32767], 4095, 24576, #[[0,1]], [0]⟩ d8588 d8594)
theorem checked926 : source926.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source927 : OrdinarySource := .rule 9 0 (.cond ⟨#[384,112,8,4,2,1], #[384,127], 191, 0, #[[0],[1,2,3,4,5]], []⟩ d8606 d5436)
theorem checked927 : source927.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source928 : OrdinarySource := .rule 14 0 (.revcond ⟨#[7], #[], 16376, 7, #[], [0]⟩ d8609 d8610 d8608 d8611)
theorem checked928 : source928.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source929 : OrdinarySource := .rule 32 0 (.revcond ⟨#[4294967292,1], #[4294967293], 2, 1, #[[0,1]], [1]⟩ d8616 d8617 d8615 d8620)
theorem checked929 : source929.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
