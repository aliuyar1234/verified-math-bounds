import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1370 : OrdinarySource := .rule 7 0 (.revcond ⟨#[70,38,22,14], #[70], 7, 70, #[[0]], [0]⟩ d7107 d11741 d7110 d11738)
theorem checked1370 : source1370.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1371 : OrdinarySource := .rule 12 0 (.cond ⟨#[4,2,1], #[5,3], 4088, 1, #[[0,2],[1,2]], [2]⟩ d11743 d11734)
theorem checked1371 : source1371.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1372 : OrdinarySource := .rule 9 0 (.cond ⟨#[481,30], #[511], 1, 0, #[[0,1]], []⟩ d11750 d8926)
theorem checked1372 : source1372.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1373 : OrdinarySource := .rule 13 0 (.revcond ⟨#[2049,1537,257,129,65,33,17,9,5,3], #[], 4097, 2049, #[], [0]⟩ d10421 d11751 d10436 d11753)
theorem checked1373 : source1373.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1374 : OrdinarySource := .rule 10 0 (.cond ⟨#[1020,2,1], #[1023], 511, 0, #[[0,1,2]], []⟩ d11760 d11730)
theorem checked1374 : source1374.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
