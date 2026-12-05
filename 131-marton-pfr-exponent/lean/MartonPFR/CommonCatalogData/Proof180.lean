import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source900 : OrdinarySource := .rule 16 0 (.cond ⟨#[37449,16384,8192,2048,1024,256,128,32,16,4,2], #[65535], 1, 0, #[[0,1,2,3,4,5,6,7,8,9,10]], []⟩ d8354 d5279)
theorem checked900 : source900.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source901 : OrdinarySource := .rule 6 0 (.cond ⟨#[44,28,3], #[44,28], 13, 0, #[[0],[1]], []⟩ d8355 d8356)
theorem checked901 : source901.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source902 : OrdinarySource := .rule 7 0 (.cond ⟨#[76,44,28,3], #[79,47,31], 2, 0, #[[0,3],[1,3],[2,3]], []⟩ d8363 d8364)
theorem checked902 : source902.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source903 : OrdinarySource := .rule 14 0 (.cond ⟨#[8192,4096,2048,2047], #[16383], 1, 0, #[[0,1,2,3]], []⟩ d8375 d5264)
theorem checked903 : source903.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source904 : OrdinarySource := .rule 12 0 (.revcond ⟨#[1024,512,511], #[1535,1023], 2048, 511, #[[0,2],[1,2]], [2]⟩ d8378 d8379 d8377 d8381)
theorem checked904 : source904.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
