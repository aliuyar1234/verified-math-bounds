import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source685 : OrdinarySource := .rule 16 0 (.cond ⟨#[65533,2], #[65535], 1, 0, #[[0,1]], []⟩ d6726 d5279)
theorem checked685 : source685.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source686 : OrdinarySource := .rule 26 0 (.cond ⟨#[67108857,4,2], #[67108863], 1, 0, #[[0,1,2]], []⟩ d6736 d5280)
theorem checked686 : source686.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source687 : OrdinarySource := .rule 26 0 (.cond ⟨#[67108861,2], #[67108863], 1, 0, #[[0,1]], []⟩ d6745 d5280)
theorem checked687 : source687.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source688 : OrdinarySource := .rule 24 0 (.cond ⟨#[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[8388672,4194368,2097216,1048640,524352,262208,131136,65600,32832,16448,8256,4160,2112,1088,576,320,192], 1, 8388609, #[[0,17],[1,17],[2,17],[3,17],[4,17],[5,17],[6,17],[7,17],[8,17],[9,17],[10,17],[11,17],[12,17],[13,17],[14,17],[15,17],[16,17]], [0]⟩ d530 d6753)
theorem checked688 : source688.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source689 : OrdinarySource := .rule 7 0 (.cond ⟨#[88,56,7], #[88,56], 25, 0, #[[0],[1]], []⟩ d6754 d6755)
theorem checked689 : source689.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
