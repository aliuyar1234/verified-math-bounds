import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source895 : OrdinarySource := .rule 14 0 (.cond ⟨#[16377,4,2], #[16383], 1, 0, #[[0,1,2]], []⟩ d8307 d5264)
theorem checked895 : source895.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source896 : OrdinarySource := .rule 22 0 (.cond ⟨#[2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12], 5, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], []⟩ d8308 d8309)
theorem checked896 : source896.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source897 : OrdinarySource := .rule 31 0 (.cond ⟨#[2147483641,4,2], #[2147483647], 1, 0, #[[0,1,2]], []⟩ d8319 d5268)
theorem checked897 : source897.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source898 : OrdinarySource := .rule 8 0 (.cond ⟨#[227,18,10,6], #[241], 1, 241, #[[0,1]], [0, 1]⟩ d4908 d8324)
theorem checked898 : source898.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source899 : OrdinarySource := .rule 16 0 (.cond ⟨#[32768,16384,8192,4096,2048,1024,1023], #[65535], 1, 0, #[[0,1,2,3,4,5,6]], []⟩ d8335 d5279)
theorem checked899 : source899.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
