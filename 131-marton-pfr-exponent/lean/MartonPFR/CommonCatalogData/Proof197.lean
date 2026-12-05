import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source985 : OrdinarySource := .rule 11 0 (.revcond ⟨#[1026,514,258,130,66,34,18,10,6], #[1040,528,272,144,80,48,10,6], 3, 1026, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6],[7],[8]], [0]⟩ d22 d9016 d28 d9013)
theorem checked985 : source985.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source986 : OrdinarySource := .rule 11 0 (.revcond ⟨#[1026,514,258,130,66,34,18,10,6], #[1056,544,288,160,96,18,10,6], 3, 0, #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8]], []⟩ d22 d9025 d28 d9022)
theorem checked986 : source986.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source987 : OrdinarySource := .rule 9 0 (.revcond ⟨#[258,130,66,34,18,10,6], #[34,18,10,6], 3, 34, #[[3],[4],[5],[6]], [3]⟩ d1753 d9031 d1752 d9028)
theorem checked987 : source987.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source988 : OrdinarySource := .rule 16 0 (.revcond ⟨#[32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[32784,16400,8208,4112,2064,1040,528,272,144,80,48,10,6], 3, 32770, #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11],[12],[13]], [0]⟩ d8749 d9039 d8750 d9036)
theorem checked988 : source988.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source989 : OrdinarySource := .rule 16 0 (.revcond ⟨#[4096,2048,1024,512,256,128,64,32,16,8,4,2,1], #[], 65535, 0, #[], []⟩ d9047 d0 d9044 d4)
theorem checked989 : source989.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
