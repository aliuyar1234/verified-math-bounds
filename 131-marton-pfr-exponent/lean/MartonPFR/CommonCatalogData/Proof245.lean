import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1225 : OrdinarySource := .rule 6 0 (.revcond ⟨#[40,22], #[62], 7, 0, #[[0,1]], []⟩ d10654 d1840 d10651 d1839)
theorem checked1225 : source1225.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1226 : OrdinarySource := .rule 17 0 (.cond ⟨#[131070,1], #[131071], 2, 0, #[[0,1]], []⟩ d10661 d10662)
theorem checked1226 : source1226.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1227 : OrdinarySource := .rule 20 0 (.revcond ⟨#[1048573,2], #[1048575], 1, 0, #[[0,1]], []⟩ d10667 d5259 d10663 d10668)
theorem checked1227 : source1227.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1228 : OrdinarySource := .rule 8 0 (.revcond ⟨#[130,66,34,18,10,6], #[160,96,18,10,6], 3, 130, #[[0,2],[1,2],[3],[4],[5]], [0]⟩ d1189 d10676 d1188 d10673)
theorem checked1228 : source1228.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1229 : OrdinarySource := .rule 10 0 (.revcond ⟨#[263,135,64,63], #[263,199,63], 519, 0, #[[0],[1,2],[3]], []⟩ d10684 d6927 d10681 d6930)
theorem checked1229 : source1229.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
