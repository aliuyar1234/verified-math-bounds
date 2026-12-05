import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source470 : OrdinarySource := .rule 6 0 (.cond ⟨#[33,17,12,3], #[33,29,3], 8, 0, #[[0],[1,2],[3]], []⟩ d4949 d4950)
theorem checked470 : source470.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source471 : OrdinarySource := .rule 16 0 (.cond ⟨#[33024,16640,8448,4352,2304,1280,768,129,65,33,17,9,5,3], #[33024,16640,8448,4352,2304,1280,768,130,66,34,18,10,6], 257, 129, #[[0],[1],[2],[3],[4],[5],[6],[7,13],[8,13],[9,13],[10,13],[11,13],[12,13]], [7]⟩ d428 d4956)
theorem checked471 : source471.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source472 : OrdinarySource := .rule 12 0 (.cond ⟨#[3591,504], #[4095], 4032, 0, #[[0,1]], []⟩ d4964 d4966)
theorem checked472 : source472.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source473 : OrdinarySource := .rule 12 0 (.cond ⟨#[4095], #[], 1, 0, #[], []⟩ d4967 d56)
theorem checked473 : source473.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source474 : OrdinarySource := .rule 13 0 (.cond ⟨#[4111,47,31], #[47,31], 1, 0, #[[1],[2]], []⟩ d4968 d4969)
theorem checked474 : source474.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
