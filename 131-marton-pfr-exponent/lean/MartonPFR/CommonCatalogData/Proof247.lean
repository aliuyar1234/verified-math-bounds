import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1235 : OrdinarySource := .rule 9 0 (.revcond ⟨#[176,112,9,5,3], #[185,121,5,3], 313, 0, #[[0,2],[1,2],[3],[4]], []⟩ d10719 d5139 d10716 d5142)
theorem checked1235 : source1235.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1236 : OrdinarySource := .rule 6 0 (.revcond ⟨#[40,18,6], #[58,6], 3, 0, #[[0,1],[2]], []⟩ d10727 d10728 d10724 d10730)
theorem checked1236 : source1236.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1237 : OrdinarySource := .rule 20 0 (.bridge ⟨#[1048320,10,6], #[], #[10,6], 1048335, 3, #[], #[[1],[2]], [0, 1, 2]⟩ d10731 d10732 d10734 d10740)
theorem checked1237 : source1237.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1238 : OrdinarySource := .rule 9 0 (.cond ⟨#[259,240,12], #[271,240], 195, 259, #[[0,2],[1]], [0]⟩ d10747 d10753)
theorem checked1238 : source1238.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1239 : OrdinarySource := .rule 7 0 (.revcond ⟨#[108,16,2], #[126], 15, 0, #[[0,1,2]], []⟩ d10762 d4206 d10759 d4205)
theorem checked1239 : source1239.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
