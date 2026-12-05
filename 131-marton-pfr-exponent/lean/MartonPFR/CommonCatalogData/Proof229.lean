import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1145 : OrdinarySource := .rule 6 0 (.cond ⟨#[38,22,14,1], #[], 32, 0, #[], []⟩ d10108 d965)
theorem checked1145 : source1145.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1146 : OrdinarySource := .rule 23 0 (.cond ⟨#[4194305,2097153,1048577,524289,262145,131073,65537,49152,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[4194305,2097153,1048577,524289,262145,131073,65537,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 16385, 0, #[[0],[1],[2],[3],[4],[5],[6],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20]], []⟩ d10109 d10110)
theorem checked1146 : source1146.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1147 : OrdinarySource := .rule 19 0 (.cond ⟨#[524285,2], #[524287], 1, 0, #[[0,1]], []⟩ d10115 d5277)
theorem checked1147 : source1147.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1148 : OrdinarySource := .rule 7 0 (.cond ⟨#[65,33,25,7], #[65,33,7], 1, 0, #[[0],[1],[3]], []⟩ d7371 d10116)
theorem checked1148 : source1148.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1149 : OrdinarySource := .rule 12 0 (.revcond ⟨#[3584,384,32,28,3], #[3587,387,35,31], 64, 3, #[[0,4],[1,4],[2,4],[3,4]], [4]⟩ d10124 d10125 d10123 d10127)
theorem checked1149 : source1149.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
