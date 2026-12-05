import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source555 : OrdinarySource := .rule 8 0 (.revcond ⟨#[65,33,17,9,5,3], #[96,17,9,5,3], 129, 0, #[[0,1],[2],[3],[4],[5]], []⟩ d5475 d5483 d5484 d5480)
theorem checked555 : source555.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source556 : OrdinarySource := .rule 16 0 (.revcond ⟨#[65280,248,4,2,1], #[65280,255], 3855, 0, #[[0],[1,2,3,4]], []⟩ d5494 d2821 d5491 d2820)
theorem checked556 : source556.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source557 : OrdinarySource := .rule 16 0 (.revcond ⟨#[65532,3], #[65535], 252, 65532, #[[0,1]], [0]⟩ d5502 d5503 d5498 d2818)
theorem checked557 : source557.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source558 : OrdinarySource := .rule 7 0 (.revcond ⟨#[67,35,12], #[79,47], 19, 67, #[[0,2],[1,2]], [0]⟩ d5512 d5518 d5509 d5515)
theorem checked558 : source558.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source559 : OrdinarySource := .rule 10 0 (.revcond ⟨#[767,256], #[1023], 255, 0, #[[0,1]], []⟩ d5527 d5307 d5523 d5310)
theorem checked559 : source559.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
