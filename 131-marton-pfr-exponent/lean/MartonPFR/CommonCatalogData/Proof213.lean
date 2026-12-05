import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1065 : OrdinarySource := .rule 18 0 (.cond ⟨#[245820,15420,1020,3], #[245820,15420,1020], 61, 0, #[[0],[1],[2]], []⟩ d9591 d9592)
theorem checked1065 : source1065.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1066 : OrdinarySource := .rule 9 0 (.cond ⟨#[384,124,2,1], #[384,127], 191, 0, #[[0],[1,2,3]], []⟩ d9601 d5436)
theorem checked1066 : source1066.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1067 : OrdinarySource := .rule 17 0 (.revcond ⟨#[122880,7680,480,30], #[122910,7710,510], 1, 30, #[[0,3],[1,3],[2,3]], [3]⟩ d9610 d9611 d9609 d9614)
theorem checked1067 : source1067.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1068 : OrdinarySource := .rule 10 0 (.revcond ⟨#[263,199,63], #[312], 519, 63, #[[0,2]], [2]⟩ d6927 d9615 d6930 d9618)
theorem checked1068 : source1068.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1069 : OrdinarySource := .inverse (.mix 1 0 d9626 d9626 d9625 d9625 d9625)
theorem checked1069 : source1069.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
