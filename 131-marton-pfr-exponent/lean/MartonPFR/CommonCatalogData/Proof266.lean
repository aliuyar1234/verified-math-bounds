import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1330 : OrdinarySource := .rule 6 0 (.revcond ⟨#[41,4,3], #[45,3], 24, 41, #[[0,1],[2]], [0]⟩ d11467 d11472 d11464 d11469)
theorem checked1330 : source1330.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1331 : OrdinarySource := .rule 6 0 (.revcond ⟨#[43,24], #[43], 7, 0, #[[0]], []⟩ d11473 d11474 d11477 d11480)
theorem checked1331 : source1331.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1332 : OrdinarySource := .rule 11 0 (.revcond ⟨#[513,257,129,65,17,9,5,3], #[513,257,129,65,9,5,3], 1057, 0, #[[0],[1],[2],[3],[5],[6],[7]], []⟩ d11278 d11279 d11483 d11486)
theorem checked1332 : source1332.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1333 : OrdinarySource := .rule 7 0 (.revcond ⟨#[64,33,9,5,3], #[97,9,5,3], 17, 64, #[[0,1],[2],[3],[4]], [0]⟩ d11493 d11498 d11490 d11495)
theorem checked1333 : source1333.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1334 : OrdinarySource := .rule 7 0 (.revcond ⟨#[81,9,5,3], #[81,12,3], 48, 0, #[[0],[1,2],[3]], []⟩ d11499 d11507 d11509 d11504)
theorem checked1334 : source1334.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
