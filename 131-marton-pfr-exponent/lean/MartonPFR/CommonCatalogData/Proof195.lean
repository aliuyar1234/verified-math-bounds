import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source975 : OrdinarySource := .rule 9 0 (.cond ⟨#[509,2], #[511], 1, 0, #[[0,1]], []⟩ d8925 d8926)
theorem checked975 : source975.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source976 : OrdinarySource := .rule 13 0 (.cond ⟨#[8190,1], #[8191], 2, 0, #[[0,1]], []⟩ d8933 d8934)
theorem checked976 : source976.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source977 : OrdinarySource := .rule 6 0 (.revcond ⟨#[34,18,10,6], #[40,24,6], 3, 34, #[[0,2],[1,2],[3]], [0]⟩ d5937 d8941 d5936 d8938)
theorem checked977 : source977.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source978 : OrdinarySource := .rule 25 0 (.sub ⟨#[16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,40,24,5,3], #[16777224,8388616,4194312,2097160,1048584,524296,262152,131080,65544,32776,16392,8200,4104,2056,1032,520,264,136,72,40,24,5,3], #[16777280,8388672,4194368,2097216,1048640,524352,262208,131136,65600,32832,16448,8256,4160,2112,1088,576,320,192,40,24,5,3], #[16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[[0,18],[1,18],[2,18],[3,18],[4,18],[5,18],[6,18],[7,18],[8,18],[9,18],[10,18],[11,18],[12,18],[13,18],[14,18],[15,18],[16,18],[17,18],[19],[20],[21],[22]], #[[0,18],[1,18],[2,18],[3,18],[4,18],[5,18],[6,18],[7,18],[8,18],[9,18],[10,18],[11,18],[12,18],[13,18],[14,18],[15,18],[16,18],[17,18],[19],[20],[21],[22]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[0,19],[0,20],[0],[21],[22]], #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0],[0],[0],[],[]]⟩ d8944 d8947 d8950 d661)
theorem checked978 : source978.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source979 : OrdinarySource := .rule 21 0 (.cond ⟨#[1048576,524288,262144,131072,65536,32768,16384,16383], #[2097151], 1, 0, #[[0,1,2,3,4,5,6,7]], []⟩ d8963 d5267)
theorem checked979 : source979.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
