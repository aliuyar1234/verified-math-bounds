import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source465 : OrdinarySource := .rule 8 0 (.cond ⟨#[227,18,10,6], #[233,24], 1, 233, #[[0,2],[1,2]], [0, 2]⟩ d4908 d4915)
theorem checked465 : source465.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source466 : OrdinarySource := .rule 15 0 (.cond ⟨#[24576,8065,126], #[24576,8191], 8193, 0, #[[0],[1,2]], []⟩ d4927 d4928)
theorem checked466 : source466.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source467 : OrdinarySource := .rule 8 0 (.cond ⟨#[255], #[], 1, 0, #[], []⟩ d4929 d56)
theorem checked467 : source467.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source468 : OrdinarySource := .rule 9 0 (.cond ⟨#[271,143,112], #[271,143], 31, 0, #[[0],[1]], []⟩ d4930 d4931)
theorem checked468 : source468.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source469 : OrdinarySource := .rule 12 0 (.cond ⟨#[3264,640,384,57,5,3], #[3392,768,5,3], 89, 3449, #[[0,2],[1,2],[4],[5]], [0, 2, 3]⟩ d4932 d4941)
theorem checked469 : source469.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
