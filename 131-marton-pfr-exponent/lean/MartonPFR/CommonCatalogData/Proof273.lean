import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1365 : OrdinarySource := .rule 26 0 (.revcond ⟨#[67108861,2], #[67108863], 1, 0, #[[0,1]], []⟩ d6745 d5280 d6741 d11713)
theorem checked1365 : source1365.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1366 : OrdinarySource := .rule 9 0 (.revcond ⟨#[121,5,3], #[124,3], 313, 5, #[[0,1],[2]], [1]⟩ d5375 d11720 d5378 d11717)
theorem checked1366 : source1366.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1367 : OrdinarySource := .rule 6 0 (.revcond ⟨#[38,22,14], #[62], 7, 0, #[[0,1,2]], []⟩ d1719 d1840 d1718 d1839)
theorem checked1367 : source1367.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1368 : OrdinarySource := .rule 10 0 (.cond ⟨#[1008,8,4,2,1], #[1023], 511, 0, #[[0,1,2,3,4]], []⟩ d11729 d11730)
theorem checked1368 : source1368.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1369 : OrdinarySource := .rule 12 0 (.revcond ⟨#[9,5,3], #[5,3], 4080, 9, #[[1],[2]], [0]⟩ d11733 d11734 d11732 d11736)
theorem checked1369 : source1369.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
