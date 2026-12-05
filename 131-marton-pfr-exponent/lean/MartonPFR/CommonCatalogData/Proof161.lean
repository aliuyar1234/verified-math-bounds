import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source805 : OrdinarySource := .rule 28 0 (.revcond ⟨#[268435449,4,2], #[268435455], 1, 0, #[[0,1,2]], []⟩ d7624 d5270 d7620 d7625)
theorem checked805 : source805.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source806 : OrdinarySource := .rule 3 0 (.revcond ⟨#[3], #[], 5, 0, #[], []⟩ d1958 d3430 d1957 d3432)
theorem checked806 : source806.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source807 : OrdinarySource := .rule 9 0 (.revcond ⟨#[386,64,34,26,4], #[450,34,30], 3, 0, #[[0,1],[2],[3,4]], []⟩ d7635 d7636 d7632 d7639)
theorem checked807 : source807.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source808 : OrdinarySource := .rule 13 0 (.revcond ⟨#[4098,2050,1026,514,258,130,66,34,18,10,6], #[4608,2560,1536,258,130,66,34,18,10,6], 3, 0, #[[0,3],[1,3],[2,3],[4],[5],[6],[7],[8],[9],[10]], []⟩ d7350 d7648 d7349 d7645)
theorem checked808 : source808.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source809 : OrdinarySource := .rule 12 0 (.revcond ⟨#[7], #[], 4088, 7, #[], [0]⟩ d7654 d5149 d7651 d5150)
theorem checked809 : source809.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
