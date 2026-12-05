import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source280 : OrdinarySource := .rule 15 10922 (.cond ⟨#[20480,1152,256,64,32,16,8,4,2,1], #[20480,1535], 5503, 0, #[[0],[1,2,3,4,5,6,7,8,9]], []⟩ d3192 d3199)
theorem checked280 : source280.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source281 : OrdinarySource := .rule 15 10922 (.cond ⟨#[20480,1535], #[20480], 5503, 1535, #[[0]], [1]⟩ d3199 d3200)
theorem checked281 : source281.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source282 : OrdinarySource := .rule 15 10922 (.cond ⟨#[2050,1026,514,258,130,66,34,18,10,6], #[2050,1026,514,258,130,66,34,10], 28675, 2050, #[[0],[1],[2],[3],[4],[5],[6],[8]], [0]⟩ d3201 d3206)
theorem checked282 : source282.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source283 : OrdinarySource := .rule 12 2730 (.cond ⟨#[2050,1026,514,258,130,66,34,18,10,6], #[2050,1026,514,258,130,66,34,10], 3, 2050, #[[0],[1],[2],[3],[4],[5],[6],[8]], [0]⟩ d3207 d3213)
theorem checked283 : source283.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source284 : OrdinarySource := .rule 12 2730 (.cond ⟨#[2050,168], #[2218], 170, 0, #[[0,1]], []⟩ d3223 d3224)
theorem checked284 : source284.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
