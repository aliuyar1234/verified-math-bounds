import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source135 : OrdinarySource := .rule 23 0 (.revcond ⟨#[7340032,786432,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1], #[7340033,786433,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 1048577, 0, #[[0,19],[1,19],[2,19],[3,19],[4,19],[5,19],[6,19],[7,19],[8,19],[9,19],[10,19],[11,19],[12,19],[13,19],[14,19],[15,19],[16,19],[17,19],[18,19]], []⟩ d1359 d1360 d1356 d1364)
theorem checked135 : source135.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source136 : OrdinarySource := .rule 23 0 (.revcond ⟨#[7340033,786433,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[7340033,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 1048577, 0, #[[0],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], []⟩ d1360 d1365 d1364 d1369)
theorem checked136 : source136.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source137 : OrdinarySource := .rule 12 0 (.revcond ⟨#[769,193,33,17,9,5,3], #[193,33,17,9,5,3], 3073, 0, #[[1],[2],[3],[4],[5],[6]], []⟩ d472 d509 d1372 d1375)
theorem checked137 : source137.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source138 : OrdinarySource := .rule 21 0 (.revcond ⟨#[786433,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[131074,65538,32770,16386,8194,2050,1026,514,258,130,34,18,10,6], 1048577, 3, #[[1,17],[2,17],[3,17],[4,17],[5,17],[7,17],[8,17],[9,17],[10,17],[11,17],[13,17],[14,17],[15,17],[16,17]], [17]⟩ d771 d1376 d774 d1379)
theorem checked138 : source138.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source139 : OrdinarySource := .rule 17 0 (.revcond ⟨#[79872,40960,24576,2047], #[81919,40960,24576], 511, 79872, #[[0,3],[1],[2]], [0]⟩ d520 d527 d517 d524)
theorem checked139 : source139.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
