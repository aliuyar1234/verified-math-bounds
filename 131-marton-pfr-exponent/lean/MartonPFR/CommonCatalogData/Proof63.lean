import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source315 : OrdinarySource := .rule 15 10922 (.revcond ⟨#[5376,128,64,32,16,8,4,2,1], #[5377,129,65,33,17,9,5,3], 16384, 1, #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8]], [8]⟩ d3502 d3503 d3499 d3506)
theorem checked315 : source315.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source316 : OrdinarySource := .rule 8 170 (.revcond ⟨#[168], #[], 2, 168, #[], [0]⟩ d3510 d3511 d3509 d3513)
theorem checked316 : source316.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source317 : OrdinarySource := .rule 12 2730 (.revcond ⟨#[2048,1024,512,256,128,64,32,16,8,4,1], #[2049,1025,513,257,129,65,33,17,9,5], 2, 1, #[[0,10],[1,10],[2,10],[3,10],[4,10],[5,10],[6,10],[7,10],[8,10],[9,10]], [10]⟩ d3518 d3519 d3517 d3522)
theorem checked317 : source317.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source318 : OrdinarySource := .rule 7 42 (.revcond ⟨#[64,32,16,8,4,1], #[65,33,17,9,5], 2, 1, #[[0,5],[1,5],[2,5],[3,5],[4,5]], [5]⟩ d3524 d3525 d3523 d3528)
theorem checked318 : source318.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source319 : OrdinarySource := .rule 17 43690 (.revcond ⟨#[65536,16384,4096,1024,512,256,128,64,32,16,8,4], #[65540,16388,4100,1028,516,260,132,68,36,20,12], 2, 4, #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11]], [11]⟩ d3535 d3536 d3534 d3539)
theorem checked319 : source319.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
