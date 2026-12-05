import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source310 : OrdinarySource := .rule 11 682 (.revcond ⟨#[1024,512,256,128,64,32,16,8,4,2], #[1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]], [9]⟩ d628 d3440 d627 d3443)
theorem checked310 : source310.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source311 : OrdinarySource := .rule 15 10922 (.revcond ⟨#[16384,4096,2048,1024,512,256,128,64,32,16,8,2], #[16386,4098,2050,1026,514,258,130,66,34,18,10], 1, 2, #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11]], [11]⟩ d3453 d3454 d3452 d3457)
theorem checked311 : source311.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source312 : OrdinarySource := .rule 25 11184810 (.revcond ⟨#[22020096,262144,86016,1024], #[22021120,263168,87040], 1, 1024, #[[0,3],[1,3],[2,3]], [3]⟩ d3467 d3468 d3466 d3471)
theorem checked312 : source312.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source313 : OrdinarySource := .rule 14 10922 (.revcond ⟨#[8192,2048,512,128,64,32,16,8,4,2], #[8194,2050,514,130,66,34,18,10,6], 1, 2, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]], [9]⟩ d3478 d3479 d3477 d3482)
theorem checked313 : source313.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source314 : OrdinarySource := .rule 17 43690 (.revcond ⟨#[87040,340], #[87380], 1, 340, #[[0,1]], [1]⟩ d3488 d3489 d3487 d3491)
theorem checked314 : source314.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
