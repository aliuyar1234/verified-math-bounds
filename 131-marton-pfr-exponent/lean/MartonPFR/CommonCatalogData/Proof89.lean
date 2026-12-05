import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source445 : OrdinarySource := .rule 7 0 (.cond ⟨#[112,15], #[15], 19, 0, #[[1]], []⟩ d4768 d4769)
theorem checked445 : source445.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source446 : OrdinarySource := .rule 7 0 (.cond ⟨#[113,15], #[15], 1, 0, #[[1]], []⟩ d4246 d4770)
theorem checked446 : source446.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source447 : OrdinarySource := .rule 7 0 (.cond ⟨#[113,8,7], #[113,15], 1, 0, #[[0],[1,2]], []⟩ d4781 d4246)
theorem checked447 : source447.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source448 : OrdinarySource := .rule 17 0 (.cond ⟨#[122895,7695,271,255], #[], 15, 271, #[], [2]⟩ d4782 d356)
theorem checked448 : source448.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source449 : OrdinarySource := .rule 7 0 (.cond ⟨#[125], #[], 1, 0, #[], []⟩ d4783 d56)
theorem checked449 : source449.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
