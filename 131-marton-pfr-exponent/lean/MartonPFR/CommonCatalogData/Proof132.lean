import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source660 : OrdinarySource := .rule 17 0 (.cond ⟨#[122895,7695,271,255], #[130560,271,255], 7680, 7695, #[[0,1],[2],[3]], [1]⟩ d6504 d6512)
theorem checked660 : source660.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source661 : OrdinarySource := .rule 7 0 (.cond ⟨#[124,3], #[127], 108, 124, #[[0,1]], [0]⟩ d6521 d6522)
theorem checked661 : source661.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source662 : OrdinarySource := .rule 7 0 (.cond ⟨#[126,1], #[127], 2, 0, #[[0,1]], []⟩ d6528 d6529)
theorem checked662 : source662.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source663 : OrdinarySource := .rule 4 0 (.cond ⟨#[13,2], #[15], 1, 0, #[[0,1]], []⟩ d6537 d1630)
theorem checked663 : source663.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source664 : OrdinarySource := .rule 11 0 (.cond ⟨#[1536,511], #[2047], 255, 1536, #[[0,1]], [0]⟩ d6547 d6553)
theorem checked664 : source664.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
