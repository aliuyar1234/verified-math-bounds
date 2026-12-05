import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source500 : OrdinarySource := .rule 16 0 (.revcond ⟨#[65532], #[], 3, 65532, #[], [0]⟩ d5157 d0 d5154 d4)
theorem checked500 : source500.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source501 : OrdinarySource := .rule 15 0 (.revcond ⟨#[7], #[], 32760, 7, #[], [0]⟩ d5164 d5165 d5161 d5167)
theorem checked501 : source501.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source502 : OrdinarySource := .rule 12 0 (.revcond ⟨#[15], #[], 4080, 15, #[], [0]⟩ d5173 d5149 d5170 d5150)
theorem checked502 : source502.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source503 : OrdinarySource := .rule 7 0 (.revcond ⟨#[60,3], #[63], 64, 3, #[[0,1]], [1]⟩ d5178 d5179 d5177 d5182)
theorem checked503 : source503.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source504 : OrdinarySource := .rule 33 0 (.revcond ⟨#[8053063695,503316495,31457295,1966095,61455,3855,255], #[8055029760,505282560,33423360,61455,3855,255], 65536, 1966095, #[[0,3],[1,3],[2,3],[4],[5],[6]], [3]⟩ d5186 d5187 d5185 d5192)
theorem checked504 : source504.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
