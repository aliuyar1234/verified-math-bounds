import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1035 : OrdinarySource := .rule 7 0 (.revcond ⟨#[3], #[], 124, 3, #[], [0]⟩ d9363 d8106 d9360 d8107)
theorem checked1035 : source1035.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1036 : OrdinarySource := .rule 6 0 (.revcond ⟨#[34,18,10,6], #[48,10,6], 3, 34, #[[0,1],[2],[3]], [0]⟩ d5937 d9370 d5936 d9367)
theorem checked1036 : source1036.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1037 : OrdinarySource := .rule 10 0 (.revcond ⟨#[513,257,129,65,17,9,5,3], #[576,320,192], 33, 513, #[[0,3],[1,3],[2,3]], [0]⟩ d5472 d9374 d5474 d9371)
theorem checked1037 : source1037.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1038 : OrdinarySource := .rule 19 0 (.cond ⟨#[262144,131072,65536,65535], #[524287], 1, 0, #[[0,1,2,3]], []⟩ d9385 d5277)
theorem checked1038 : source1038.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1039 : OrdinarySource := .rule 13 0 (.cond ⟨#[4681,2048,1024,256,128,32,16,4,2], #[8191], 1, 0, #[[0,1,2,3,4,5,6,7,8]], []⟩ d9401 d9402)
theorem checked1039 : source1039.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
