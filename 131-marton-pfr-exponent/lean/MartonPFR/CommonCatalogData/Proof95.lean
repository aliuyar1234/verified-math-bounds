import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source475 : OrdinarySource := .rule 9 0 (.cond ⟨#[480,31], #[31], 35, 0, #[[1]], []⟩ d4970 d4971)
theorem checked475 : source475.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source476 : OrdinarySource := .rule 16 0 (.cond ⟨#[49152,16381], #[49152], 16385, 0, #[[0]], []⟩ d4972 d4973)
theorem checked476 : source476.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source477 : OrdinarySource := .rule 20 0 (.cond ⟨#[524289,262145,131073,65537,32769,16385,8193,4097,2049,1536,257,129,65,33,17,9,5,3], #[524289,262145,131073,65537,32769,16385,8193,4097,2049,257,129,65,33,17,9,5,3], 513, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[10],[11],[12],[13],[14],[15],[16],[17]], []⟩ d2731 d4974)
theorem checked477 : source477.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source478 : OrdinarySource := .rule 30 0 (.cond ⟨#[536870976,268435520,134217792,67108928,33554496,16777280,8388672,4194368,2097216,1048640,524352,262208,131136,65600,32832,16448,8256,4160,2112,1088,576,320,192,33,17,9,5,3], #[536870976,268435520,134217792,67108928,33554496,16777280,8388672,4194368,2097216,1048640,524352,262208,131136,65600,32832,16448,8256,4160,2112,1088,576,320,192,36,20,12,3], 65, 33, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23,26],[24,26],[25,26],[27]], [23]⟩ d4975 d4987)
theorem checked478 : source478.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source479 : OrdinarySource := .rule 6 0 (.cond ⟨#[56,7], #[7], 9, 0, #[[1]], []⟩ d4988 d4989)
theorem checked479 : source479.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
