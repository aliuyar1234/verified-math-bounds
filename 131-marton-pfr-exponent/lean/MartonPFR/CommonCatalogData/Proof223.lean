import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1115 : OrdinarySource := .rule 22 0 (.revcond ⟨#[14847,2047], #[2047], 4177920, 14847, #[[1]], [0]⟩ d9947 d9948 d9944 d9951)
theorem checked1115 : source1115.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1116 : OrdinarySource := .rule 16 0 (.revcond ⟨#[8209,4113,2065,1041,144,80,48], #[9216,5120,3072,144,80,48], 49934, 1041, #[[0,3],[1,3],[2,3],[4],[5],[6]], [3]⟩ d9958 d6812 d9955 d6816)
theorem checked1116 : source1116.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1117 : OrdinarySource := .rule 10 0 (.revcond ⟨#[256,192,49,9,5,3], #[305,241,9,5,3], 512, 49, #[[0,2],[1,2],[3],[4],[5]], [2]⟩ d9963 d6973 d9962 d6976)
theorem checked1117 : source1117.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1118 : OrdinarySource := .rule 6 0 (.add (.cond ⟨#[57,7], #[], 1, 0, #[], []⟩ d6019 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked1118 : source1118.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1119 : OrdinarySource := .rule 14 0 (.revcond ⟨#[1], #[], 16383, 0, #[], []⟩ d9967 d8610 d9964 d8611)
theorem checked1119 : source1119.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
