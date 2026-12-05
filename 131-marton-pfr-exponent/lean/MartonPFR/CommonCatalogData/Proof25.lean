import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source125 : OrdinarySource := .rule 12 0 (.revcond ⟨#[2048,1024,512,256,128,64,32,16,8,4,2], #[2050,1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,10],[1,10],[2,10],[3,10],[4,10],[5,10],[6,10],[7,10],[8,10],[9,10]], [10]⟩ d1263 d1264 d1262 d1267)
theorem checked125 : source125.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source126 : OrdinarySource := .rule 12 0 (.revcond ⟨#[2051,1027,515,387,35,19,11,7], #[520], 67, 11, #[[2,6]], [6]⟩ d303 d1268 d1025 d1271)
theorem checked126 : source126.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source127 : OrdinarySource := .rule 8 0 (.revcond ⟨#[240,15], #[255], 23, 0, #[[0,1]], []⟩ d329 d1272 d1276 d1281)
theorem checked127 : source127.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source128 : OrdinarySource := .rule 28 0 (.revcond ⟨#[251662080,15732480,986880,65280,255], #[267386880,986880,65280,255], 3855, 251662080, #[[0,1],[2],[3],[4]], [0]⟩ d1093 d1292 d1097 d1288)
theorem checked128 : source128.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source129 : OrdinarySource := .rule 13 0 (.revcond ⟨#[2559,1535,1023], #[1535,1023], 4607, 0, #[[1],[2]], []⟩ d980 d1293 d983 d1296)
theorem checked129 : source129.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
