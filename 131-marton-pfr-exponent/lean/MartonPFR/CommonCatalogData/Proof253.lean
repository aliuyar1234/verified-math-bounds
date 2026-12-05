import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1265 : OrdinarySource := .rule 10 0 (.revcond ⟨#[532,276,144,80,48,12], #[768,144,80,48,12], 275, 532, #[[0,1],[2],[3],[4],[5]], [0]⟩ d10960 d10968 d10957 d10965)
theorem checked1265 : source1265.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1266 : OrdinarySource := .rule 16 0 (.cond ⟨#[32769,16385,8193,4097,2049,1025,513,384,65,33,17,9,5,3], #[32770,16386,8194,4098,2050,1026,514,66,34,18,10,6], 129, 387, #[[0,13],[1,13],[2,13],[3,13],[4,13],[5,13],[6,13],[8,13],[9,13],[10,13],[11,13],[12,13]], [7, 13]⟩ d426 d10969)
theorem checked1266 : source1266.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1267 : OrdinarySource := .rule 7 0 (.revcond ⟨#[79,19], #[79], 35, 19, #[[0]], [1]⟩ d7974 d10972 d7978 d10971)
theorem checked1267 : source1267.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1268 : OrdinarySource := .rule 7 0 (.revcond ⟨#[47,31], #[48], 79, 0, #[[0,1]], []⟩ d7575 d10976 d7577 d10973)
theorem checked1268 : source1268.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1269 : OrdinarySource := .rule 14 0 (.cond ⟨#[8193,4097,2049,1025,513,257,192,33,17,9,5,3], #[8194,2050,1026,514,258,34,18,10,6], 65, 195, #[[0,11],[2,11],[3,11],[4,11],[5,11],[7,11],[8,11],[9,11],[10,11]], [6, 11]⟩ d528 d10977)
theorem checked1269 : source1269.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
