import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1015 : OrdinarySource := .rule 12 0 (.sub ⟨#[4080,8,4,2,1], #[3072,1009,9,5,3], #[4081,9,5,3], #[3072,1008,8,4,2,1], #[[0,4],[1,4],[2,4],[3,4]], #[[0,1],[2],[3],[4]], #[[],[0],[1],[2],[3],[4]], #[[0],[0],[],[],[],[]]⟩ d7173 d9245 d9246 d9250)
theorem checked1015 : source1015.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1016 : OrdinarySource := .rule 8 0 (.cond ⟨#[176,78,1], #[176,79], 63, 0, #[[0],[1,2]], []⟩ d9260 d6570)
theorem checked1016 : source1016.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1017 : OrdinarySource := .rule 13 0 (.cond ⟨#[4100,2052,1028,516,260,132,68,36,20,12,3], #[4100,2052,1028,516,260,132,68,36,20,12], 5, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], []⟩ d9261 d9262)
theorem checked1017 : source1017.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1018 : OrdinarySource := .rule 6 0 (.cond ⟨#[48,8,7], #[48,15], 35, 8, #[[0],[1,2]], [1]⟩ d9269 d9274)
theorem checked1018 : source1018.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1019 : OrdinarySource := .rule 13 0 (.revcond ⟨#[4100,2052,1028,516,260,132,68,36,20,12,3], #[2052,1028,516,260,132,68,36,20,12,3], 5, 0, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], []⟩ d9261 d9275 d9279 d9282)
theorem checked1019 : source1019.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
