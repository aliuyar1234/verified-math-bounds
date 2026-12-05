import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source350 : OrdinarySource := .rule 8 170 (.revcond ⟨#[252,3], #[255], 12, 252, #[[0,1]], [0]⟩ d3839 d3843 d3838 d3841)
theorem checked350 : source350.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source351 : OrdinarySource := .rule 5 10 (.revcond ⟨#[27,4], #[31], 1, 0, #[[0,1]], []⟩ d3852 d3853 d3848 d3854)
theorem checked351 : source351.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source352 : OrdinarySource := .rule 15 10922 (.revcond ⟨#[28672,2050,1026,514,258,130,66,34,18,10,6], #[10,6], 3, 0, #[[9],[10]], []⟩ d3859 d3860 d3856 d3863)
theorem checked352 : source352.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source353 : OrdinarySource := .rule 9 170 (.revcond ⟨#[337,4], #[341], 1, 0, #[[0,1]], []⟩ d3871 d3872 d3868 d3876)
theorem checked353 : source353.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source354 : OrdinarySource := .rule 39 183251937962 (.revcond ⟨#[366414397440,89456640,21509,341], #[366414397440,89456640,21840], 1376261, 341, #[[0],[1],[2,3]], [3]⟩ d3887 d3896 d3884 d3893)
theorem checked354 : source354.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
