import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1310 : OrdinarySource := .rule 10 0 (.cond ⟨#[515,259,131,99,19,11,7], #[515,259,131,99,19,11], 3, 515, #[[0],[1],[2],[3],[4],[5]], [0]⟩ d11296 d11304)
theorem checked1310 : source1310.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1311 : OrdinarySource := .rule 24 0 (.cond ⟨#[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[8404992,4210688,2113536,1064960,540672,278528,147456,81920,49152,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 1, 8388609, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22]], [0]⟩ d530 d11316)
theorem checked1311 : source1311.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1312 : OrdinarySource := .rule 14 0 (.cond ⟨#[8703,4607,3583,1023], #[8704,4608,3583], 511, 4607, #[[0,3],[1,3],[2]], [1]⟩ d11317 d11328)
theorem checked1312 : source1312.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1313 : OrdinarySource := .rule 13 0 (.revcond ⟨#[4608,2560,1536,288,160,96], #[4704,2656,1632,320,192], 1, 96, #[[0,5],[1,5],[2,5],[3,5],[4,5]], [5]⟩ d11334 d11335 d11333 d11338)
theorem checked1313 : source1313.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1314 : OrdinarySource := .rule 9 0 (.revcond ⟨#[480,30], #[510], 1, 30, #[[0,1]], [1]⟩ d11341 d5466 d11340 d5468)
theorem checked1314 : source1314.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
