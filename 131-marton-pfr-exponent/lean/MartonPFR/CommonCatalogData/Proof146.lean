import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source730 : OrdinarySource := .rule 12 0 (.revcond ⟨#[4032,63], #[4095], 95, 0, #[[0,1]], []⟩ d6682 d7020 d7022 d7026)
theorem checked730 : source730.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source731 : OrdinarySource := .rule 9 0 (.revcond ⟨#[462,32,1], #[495], 31, 0, #[[0,1,2]], []⟩ d7034 d7035 d7031 d7037)
theorem checked731 : source731.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source732 : OrdinarySource := .rule 9 0 (.revcond ⟨#[495], #[], 31, 0, #[], []⟩ d7035 d7038 d7037 d7040)
theorem checked732 : source732.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source733 : OrdinarySource := .rule 10 0 (.revcond ⟨#[513,257,129,65,17,9,5,3], #[513,257,129,65,9,5,3], 33, 0, #[[0],[1],[2],[3],[5],[6],[7]], []⟩ d5472 d7041 d5474 d7043)
theorem checked733 : source733.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source734 : OrdinarySource := .rule 10 0 (.revcond ⟨#[514,258,194,48,10,6,1], #[515,259,195,48,11,7], 19, 0, #[[0,6],[1,6],[2,6],[3],[4,6],[5,6]], []⟩ d7053 d473 d7049 d2694)
theorem checked734 : source734.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
