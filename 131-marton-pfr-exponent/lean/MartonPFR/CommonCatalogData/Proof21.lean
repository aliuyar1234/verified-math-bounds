import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source105 : OrdinarySource := .rule 3 0 (.add (.cond ⟨#[6], #[], 2, 0, #[], []⟩ d1118 d831) (.revcond ⟨#[], #[], 2, 0, #[], []⟩ d831 d831 d830 d830))
theorem checked105 : source105.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source106 : OrdinarySource := .rule 6 0 (.add (.cond ⟨#[63], #[], 1, 0, #[], []⟩ d1119 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked106 : source106.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source107 : OrdinarySource := .rule 7 0 (.add (.cond ⟨#[95,63], #[], 1, 0, #[], []⟩ d1120 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked107 : source107.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source108 : OrdinarySource := .rule 14 0 (.sub ⟨#[8703,4607,3583,1023], #[8192,4096,2048,1024,512], #[8704,4608,3584], #[8192,4096,2048,1024,512,511], #[[0,3],[1,3],[2,3]], #[[0,4],[1,4],[2,3,4]], #[[],[0,1],[],[0,2],[0,3],[0]], #[[0],[0],[2],[0,2],[0],[0]]⟩ d1121 d546 d1122 d1126)
theorem checked108 : source108.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source109 : OrdinarySource := .rule 28 0 (.revcond ⟨#[100663297,16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 134217729, 0, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24]], []⟩ d117 d118 d1129 d1132)
theorem checked109 : source109.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
