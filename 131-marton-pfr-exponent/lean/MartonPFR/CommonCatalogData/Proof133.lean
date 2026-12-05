import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source665 : OrdinarySource := .rule 8 0 (.cond ⟨#[156,92,60,3], #[160,96,3], 5, 0, #[[0,2],[1,2],[3]], []⟩ d6554 d6558)
theorem checked665 : source665.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source666 : OrdinarySource := .rule 21 0 (.cond ⟨#[1572864,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 524289, 1572864, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], [0]⟩ d258 d6559)
theorem checked666 : source666.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source667 : OrdinarySource := .rule 8 0 (.cond ⟨#[176,76,2,1], #[176,79], 63, 0, #[[0],[1,2,3]], []⟩ d6569 d6570)
theorem checked667 : source667.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source668 : OrdinarySource := .rule 8 0 (.cond ⟨#[176,79], #[176], 63, 79, #[[0]], [1]⟩ d6570 d6571)
theorem checked668 : source668.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source669 : OrdinarySource := .rule 12 0 (.cond ⟨#[2048,1024,512,256,255], #[4095], 1, 0, #[[0,1,2,3,4]], []⟩ d6582 d4967)
theorem checked669 : source669.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
