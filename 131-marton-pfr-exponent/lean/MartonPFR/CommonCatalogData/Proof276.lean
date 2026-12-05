import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1380 : OrdinarySource := .rule 11 0 (.revcond ⟨#[903,71,63], #[71,63], 1031, 0, #[[1],[2]], []⟩ d11796 d11797 d11800 d11803)
theorem checked1380 : source1380.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1381 : OrdinarySource := .rule 22 0 (.bridge ⟨#[1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[1049088,524800,262656,131584,66048,33280,16896,8704,4608,2560,1536], #[1835009,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 2097664, 2097153, #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11]], #[[0,1,2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19]], [11]⟩ d11804 d10376 d11807 d11808)
theorem checked1381 : source1381.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1382 : OrdinarySource := .rule 7 0 (.cond ⟨#[96,28,3], #[124,3], 5, 0, #[[0,1],[2]], []⟩ d11816 d9545)
theorem checked1382 : source1382.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1383 : OrdinarySource := .rule 22 0 (.revcond ⟨#[1048577,524288,262144,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[1835009,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 2097153, 0, #[[0,1,2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19]], []⟩ d10375 d10376 d10372 d10414)
theorem checked1383 : source1383.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1384 : OrdinarySource := .rule 22 0 (.revcond ⟨#[1835009,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[131074,65538,32770,16386,8194,2050,1026,514,258,130,34,18,10,6], 2097153, 3, #[[1,17],[2,17],[3,17],[4,17],[5,17],[7,17],[8,17],[9,17],[10,17],[11,17],[13,17],[14,17],[15,17],[16,17]], [17]⟩ d10376 d11817 d10414 d11820)
theorem checked1384 : source1384.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
