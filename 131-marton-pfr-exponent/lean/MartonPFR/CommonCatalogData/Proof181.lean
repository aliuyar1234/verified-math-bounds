import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source905 : OrdinarySource := .rule 17 0 (.revcond ⟨#[65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32], #[65568,32800,16416,8224,4128,2080,1056,544,288,160,96], 31, 32, #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11]], [11]⟩ d8393 d8394 d8390 d8397)
theorem checked905 : source905.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source906 : OrdinarySource := .rule 24 0 (.revcond ⟨#[7340032,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1], #[7340033,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 8388608, 1, #[[0,20],[1,20],[2,20],[3,20],[4,20],[5,20],[6,20],[7,20],[8,20],[9,20],[10,20],[11,20],[12,20],[13,20],[14,20],[15,20],[16,20],[17,20],[18,20],[19,20]], [20]⟩ d8410 d8411 d8407 d8414)
theorem checked906 : source906.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source907 : OrdinarySource := .rule 7 0 (.add (.cond ⟨#[121,7], #[], 1, 0, #[], []⟩ d7750 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked907 : source907.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source908 : OrdinarySource := .rule 13 0 (.revcond ⟨#[1], #[], 8190, 1, #[], [0]⟩ d8420 d7403 d8417 d7402)
theorem checked908 : source908.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source909 : OrdinarySource := .rule 22 0 (.revcond ⟨#[2097153,1048577,524289,262145,131073,65537,32769,24576,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[2097153,1048577,524289,262145,131073,65537,32769,24576,6144,1025,513,257,129,65,33,17,9,5,3], 8193, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8,9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19]], []⟩ d8421 d8433 d8436 d8429)
theorem checked909 : source909.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
