import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1170 : OrdinarySource := .rule 10 0 (.sub ⟨#[768,131,67,35,19], #[540,284,144,80,48], #[768,144,80,48], #[527,271,131,67,35,19], #[[0],[1,4],[2,4],[3,4]], #[[0,1],[2],[3],[4]], #[[4],[0,4],[1],[2],[3],[4]], #[[0],[0],[],[],[],[]]⟩ d10251 d10252 d10254 d10255)
theorem checked1170 : source1170.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1171 : OrdinarySource := .rule 13 0 (.cyclic d10261 d10264 d10265 d7349 d7350 #[[10],[0,1,10],[0,2,10],[0,3,10],[0,4,10],[0,10],[5],[6],[7],[8],[9]] #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8],[9],[10],[0]])
theorem checked1171 : source1171.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1172 : OrdinarySource := .rule 9 0 (.bridge ⟨#[256,128,64,32,16,8,6], #[262,134,70,38,22,14], #[], 7, 1, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6]], #[], [6]⟩ d10266 d56 d10269 d10275)
theorem checked1172 : source1172.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1173 : OrdinarySource := .rule 25 0 (.cond ⟨#[16777217,8388609,4194305,2097153,1048577,524289,262145,131073,98304,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[16777217,8388609,4194305,2097153,1048577,524289,262145,131073,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 32769, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22]], []⟩ d10276 d10277)
theorem checked1173 : source1173.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1174 : OrdinarySource := .rule 12 0 (.cond ⟨#[2051,1027,515,387,96,19,11,7], #[2052,1028,516,388,20,12], 35, 7, #[[0,7],[1,7],[2,7],[3,7],[5,7],[6,7]], [7]⟩ d304 d10278)
theorem checked1174 : source1174.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
