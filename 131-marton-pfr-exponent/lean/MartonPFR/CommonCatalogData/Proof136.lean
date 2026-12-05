import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source680 : OrdinarySource := .rule 12 0 (.cond ⟨#[4032,63], #[63], 95, 0, #[[1]], []⟩ d6682 d6683)
theorem checked680 : source680.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source681 : OrdinarySource := .rule 9 0 (.cond ⟨#[451,35,28], #[479,63], 31, 0, #[[0,2],[1,2]], []⟩ d6694 d6695)
theorem checked681 : source681.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source682 : OrdinarySource := .rule 9 0 (.cond ⟨#[496,15], #[15], 259, 0, #[[1]], []⟩ d6700 d6701)
theorem checked682 : source682.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source683 : OrdinarySource := .rule 16 0 (.cond ⟨#[57600,4096,2048,1024,512,240,8,4,2,1], #[58112,4608,2560,1536,241,9,5,3], 369, 0, #[[0,4],[1,4],[2,4],[3,4],[5,9],[6,9],[7,9],[8,9]], []⟩ d6716 d4990)
theorem checked683 : source683.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source684 : OrdinarySource := .rule 13 0 (.cond ⟨#[6144,1537,257,129,65,33,17,9,5,3], #[1537,257,129,65,33,17,9,5,3], 2049, 0, #[[1],[2],[3],[4],[5],[6],[7],[8],[9]], []⟩ d6717 d6718)
theorem checked684 : source684.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
