import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source790 : OrdinarySource := .rule 9 0 (.cond ⟨#[284,156,92,60,3], #[288,160,96,3], 5, 0, #[[0,3],[1,3],[2,3],[4]], []⟩ d7507 d7514)
theorem checked790 : source790.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source791 : OrdinarySource := .rule 9 0 (.cond ⟨#[384,120,4,2,1], #[384,127], 191, 0, #[[0],[1,2,3,4]], []⟩ d7524 d5436)
theorem checked791 : source791.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source792 : OrdinarySource := .rule 9 0 (.cond ⟨#[384,127], #[384], 191, 511, #[[0]], [0, 1]⟩ d5436 d7528)
theorem checked792 : source792.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source793 : OrdinarySource := .rule 14 0 (.cond ⟨#[8195,4099,2051,1027,771,192,35,19,11,7], #[8196,4100,2052,1028,192,36,20,12], 67, 199, #[[0,9],[1,9],[2,9],[3,9],[5],[6,9],[7,9],[8,9]], [5, 9]⟩ d7145 d7535)
theorem checked793 : source793.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source794 : OrdinarySource := .rule 10 0 (.revcond ⟨#[768,128,96,16], #[784,144,112], 1, 16, #[[0,3],[1,3],[2,3]], [3]⟩ d7542 d7543 d7541 d7546)
theorem checked794 : source794.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
