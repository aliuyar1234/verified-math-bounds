import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source290 : OrdinarySource := .rule 5 10 (.cond ⟨#[30,1], #[31], 2, 0, #[[0,1]], []⟩ d3271 d3272)
theorem checked290 : source290.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source291 : OrdinarySource := .rule 16 43690 (.cond ⟨#[32770,16386,8194,4098,2050,1026,514,258,130,65,34,17,10,5], #[32770,16386,8194,4098,2050,1026,514,258,130,68,34,20,10], 3, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9,13],[10],[11,13],[12]], []⟩ d3273 d3282)
theorem checked291 : source291.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source292 : OrdinarySource := .rule 16 43690 (.cond ⟨#[32784,16400,8208,4112,2064,1040,528,272,144,80,48,9,5,3], #[32784,16400,8208,4112,2064,1040,528,272,144,80,48,10,6], 17, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11,13],[12,13]], []⟩ d3283 d3292)
theorem checked292 : source292.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source293 : OrdinarySource := .rule 9 170 (.cond ⟨#[337], #[], 1, 0, #[], []⟩ d3293 d56)
theorem checked293 : source293.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source294 : OrdinarySource := .rule 6 42 (.cond ⟨#[36,20,12,3], #[36,20,12], 5, 0, #[[0],[1],[2]], []⟩ d3294 d3295)
theorem checked294 : source294.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
