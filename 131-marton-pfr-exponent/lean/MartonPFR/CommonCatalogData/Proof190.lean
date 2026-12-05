import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source950 : OrdinarySource := .rule 28 0 (.cond ⟨#[268435453,2], #[268435455], 1, 0, #[[0,1]], []⟩ d7918 d5270)
theorem checked950 : source950.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source951 : OrdinarySource := .rule 12 0 (.cond ⟨#[3072,960,32,16,8,4,2,1], #[3072,1023], 1535, 0, #[[0],[1,2,3,4,5,6,7]], []⟩ d8761 d371)
theorem checked951 : source951.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source952 : OrdinarySource := .rule 6 0 (.cond ⟨#[47,31], #[47], 1, 47, #[[0]], [0]⟩ d5275 d8768)
theorem checked952 : source952.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source953 : OrdinarySource := .rule 6 0 (.cond ⟨#[62,1], #[63], 2, 0, #[[0,1]], []⟩ d8774 d8775)
theorem checked953 : source953.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source954 : OrdinarySource := .rule 7 0 (.cond ⟨#[65,33,20,8,3], #[65,33,28,3], 5, 0, #[[0],[1],[2,3],[4]], []⟩ d8785 d5000)
theorem checked954 : source954.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
