import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1215 : OrdinarySource := .rule 6 0 (.cond ⟨#[32,16,9,5,3], #[51,10,6], 1, 0, #[[0,1,4],[2,4],[3,4]], []⟩ d10571 d5276)
theorem checked1215 : source1215.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1216 : OrdinarySource := .rule 24 0 (.cond ⟨#[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[9437184,5242880,3145728], 1, 8388609, #[[0,3],[1,3],[2,3]], [0]⟩ d530 d10576)
theorem checked1216 : source1216.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1217 : OrdinarySource := .rule 21 0 (.revcond ⟨#[1048576,524288,262144,262143], #[2097151], 1, 0, #[[0,1,2,3]], []⟩ d8532 d5267 d8529 d9702)
theorem checked1217 : source1217.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1218 : OrdinarySource := .rule 11 0 (.sub ⟨#[1544,264,136,72,40,24,4,2,1], #[1537,256,128,64,32,16,8,5,3], #[1545,264,136,72,40,24,5,3], #[1536,256,128,64,32,16,8,4,2,1], #[[0,8],[1],[2],[3],[4],[5],[6,8],[7,8]], #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6],[7],[8]], #[[8],[0,1,8],[0,2,8],[0,3,8],[0,4,8],[0,5,8],[0,8],[6],[7],[8]], #[[0],[0],[0],[0],[0],[0],[0],[],[],[]]⟩ d10579 d10583 d10584 d10587)
theorem checked1218 : source1218.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1219 : OrdinarySource := .rule 31 0 (.cond ⟨#[1073741824,536870912,286331153,134217728,67108864,33554432,8388608,4194304,2097152,524288,262144,131072,32768,16384,8192,2048,1024,512,128,64,32,8,4,2], #[2147483647], 1, 0, #[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]], []⟩ d10610 d5268)
theorem checked1219 : source1219.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
