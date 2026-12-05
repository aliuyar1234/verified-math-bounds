import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1175 : OrdinarySource := .rule 8 0 (.cond ⟨#[241,8,4,2], #[255], 1, 0, #[[0,1,2,3]], []⟩ d10284 d4929)
theorem checked1175 : source1175.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1176 : OrdinarySource := .rule 19 0 (.revcond ⟨#[262144,131072,122880,4096,2048,1920], #[264064,132992,124800,6016,3968], 1, 1920, #[[0,5],[1,5],[2,5],[3,5],[4,5]], [5]⟩ d10296 d10297 d10295 d10300)
theorem checked1176 : source1176.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1177 : OrdinarySource := .rule 24 0 (.revcond ⟨#[8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[8388610,4194306,2097154,1048578,524290,262146,131074,65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,22],[1,22],[2,22],[3,22],[4,22],[5,22],[6,22],[7,22],[8,22],[9,22],[10,22],[11,22],[12,22],[13,22],[14,22],[15,22],[16,22],[17,22],[18,22],[19,22],[20,22],[21,22]], [22]⟩ d10304 d10305 d10303 d10306)
theorem checked1177 : source1177.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1178 : OrdinarySource := .rule 25 0 (.revcond ⟨#[16777217,8388609,4194305,2097153,1048577,524289,262145,196608,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[16777217,8388609,4194305,2097153,1048577,524289,262145,196608,49152,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 65537, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8,9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22]], []⟩ d10307 d10319 d10322 d10315)
theorem checked1178 : source1178.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1179 : OrdinarySource := .rule 17 0 (.revcond ⟨#[32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[49152,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 65537, 0, #[[0,1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14]], []⟩ d10323 d10331 d10332 d10328)
theorem checked1179 : source1179.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
