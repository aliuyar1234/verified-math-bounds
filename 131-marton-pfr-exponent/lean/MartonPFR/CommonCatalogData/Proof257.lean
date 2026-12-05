import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1285 : OrdinarySource := .rule 16 0 (.revcond ⟨#[65533,2], #[65535], 1, 0, #[[0,1]], []⟩ d6726 d5279 d6722 d7092)
theorem checked1285 : source1285.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1286 : OrdinarySource := .rule 6 0 (.cond ⟨#[51,12], #[63], 8, 0, #[[0,1]], []⟩ d11115 d11116)
theorem checked1286 : source1286.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1287 : OrdinarySource := .rule 10 0 (.revcond ⟨#[513,257,129,65,17,9,5,3], #[520,264,136,72,24], 33, 9, #[[0,5],[1,5],[2,5],[3,5],[4,5]], [5]⟩ d5472 d11117 d5474 d11119)
theorem checked1287 : source1287.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1288 : OrdinarySource := .rule 13 0 (.revcond ⟨#[4100,2052,1028,516,260,132,68,36,20,12,1], #[4100,2052,1028,516,260,132,68,36,20,12], 6, 1, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], [10]⟩ d11125 d11126 d11122 d11128)
theorem checked1288 : source1288.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1289 : OrdinarySource := .rule 13 0 (.revcond ⟨#[4097,2049,1025,513,257,129,65,33,17,9], #[], 7, 1025, #[], [2]⟩ d11129 d11130 d11132 d11134)
theorem checked1289 : source1289.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
