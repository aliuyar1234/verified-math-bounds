import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1000 : OrdinarySource := .rule 6 0 (.cond ⟨#[39,16,15], #[39,31], 35, 0, #[[0],[1,2]], []⟩ d9129 d9134)
theorem checked1000 : source1000.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1001 : OrdinarySource := .rule 13 0 (.cond ⟨#[5120,3072,8,4,2,1], #[5120,3072,9,5,3], 2033, 0, #[[0],[1],[2,5],[3,5],[4,5]], []⟩ d9141 d9142)
theorem checked1001 : source1001.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1002 : OrdinarySource := .rule 7 0 (.cond ⟨#[68,36,20,12,3], #[68,36,20,12], 5, 0, #[[0],[1],[2],[3]], []⟩ d9143 d7105)
theorem checked1002 : source1002.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1003 : OrdinarySource := .rule 17 0 (.cond ⟨#[81920,49152,2048,1024,512,256,36,20,12], #[81920,49152,2304,1280,768,36,20,12], 29127, 0, #[[0],[1],[2,5],[3,5],[4,5],[6],[7],[8]], []⟩ d9154 d9155)
theorem checked1003 : source1003.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1004 : OrdinarySource := .rule 24 0 (.cond ⟨#[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[8388612,4194308,2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], 1, 0, #[[0,21],[1,21],[2,21],[3,21],[4,21],[5,21],[6,21],[7,21],[8,21],[9,21],[10,21],[11,21],[12,21],[13,21],[14,21],[15,21],[16,21],[17,21],[18,21],[19,21],[20,21],[22]], []⟩ d530 d9163)
theorem checked1004 : source1004.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
