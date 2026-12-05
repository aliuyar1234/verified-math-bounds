import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1360 : OrdinarySource := .rule 10 0 (.add (.cond ⟨#[516,260,132,68,36,20,12], #[], 4, 0, #[], []⟩ d10798 d11688) (.revcond ⟨#[], #[], 4, 0, #[], []⟩ d11688 d11688 d11689 d11689))
theorem checked1360 : source1360.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1361 : OrdinarySource := .rule 10 0 (.cond ⟨#[8,4,2,1], #[9,5,3], 1008, 1, #[[0,3],[1,3],[2,3]], [3]⟩ d11691 d11692)
theorem checked1361 : source1361.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1362 : OrdinarySource := .rule 11 0 (.revcond ⟨#[513,257,129,65,33,17,9,5,3], #[768,129,65,33,17,9,5,3], 1025, 0, #[[0,1],[2],[3],[4],[5],[6],[7],[8]], []⟩ d11693 d11701 d11702 d11698)
theorem checked1362 : source1362.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1363 : OrdinarySource := .rule 7 0 (.revcond ⟨#[70,38,22,14], #[70,38,22], 7, 70, #[[0],[1],[2]], [0]⟩ d7107 d11708 d7110 d11705)
theorem checked1363 : source1363.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1364 : OrdinarySource := .rule 7 0 (.revcond ⟨#[70,38,22,14], #[96], 7, 70, #[[0,1]], [0]⟩ d7107 d11712 d7110 d11709)
theorem checked1364 : source1364.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
