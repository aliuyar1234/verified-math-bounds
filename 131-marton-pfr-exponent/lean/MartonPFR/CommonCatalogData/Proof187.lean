import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source935 : OrdinarySource := .rule 12 0 (.sub ⟨#[4094,1], #[4089,6], #[4095], #[4088,6,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d5719 d8662 d384 d8663)
theorem checked935 : source935.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source936 : OrdinarySource := .inverse (.mix 1 0 d8671 d8671 d8670 d8670 d8670)
theorem checked936 : source936.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source937 : OrdinarySource := .rule 24 0 (.cond ⟨#[16777209,4,2], #[16777215], 1, 0, #[[0,1,2]], []⟩ d8642 d5265)
theorem checked937 : source937.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source938 : OrdinarySource := .rule 12 0 (.cond ⟨#[3072,1016,4,2,1], #[3072,1023], 1535, 0, #[[0],[1,2,3,4]], []⟩ d8681 d371)
theorem checked938 : source938.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source939 : OrdinarySource := .rule 14 0 (.revcond ⟨#[16256,1], #[16257], 126, 1, #[[0,1]], [1]⟩ d8690 d8691 d8687 d8694)
theorem checked939 : source939.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
