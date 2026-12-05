import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source870 : OrdinarySource := .rule 21 0 (.revcond ⟨#[71939,39171,22787,1280,768,231,20,12], #[81920,49152,1280,768,231,20,12], 1974272, 22787, #[[0,2],[1,2],[3],[4],[5],[6],[7]], [2]⟩ d8117 d8118 d8114 d8125)
theorem checked870 : source870.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source871 : OrdinarySource := .rule 16 0 (.revcond ⟨#[65280,1], #[65281], 254, 1, #[[0,1]], [1]⟩ d8130 d8131 d8127 d8133)
theorem checked871 : source871.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source872 : OrdinarySource := .rule 21 0 (.revcond ⟨#[1572864,524287], #[2097151], 262143, 1572864, #[[0,1]], [0]⟩ d8142 d8148 d8139 d8145)
theorem checked872 : source872.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source873 : OrdinarySource := .rule 8 0 (.revcond ⟨#[242,10,6], #[10,6], 3, 0, #[[1],[2]], []⟩ d8149 d8150 d8153 d1602)
theorem checked873 : source873.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source874 : OrdinarySource := .rule 16 0 (.revcond ⟨#[32768,16384,8192,8191], #[65535], 1, 0, #[[0,1,2,3]], []⟩ d8164 d5279 d8161 d7092)
theorem checked874 : source874.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
