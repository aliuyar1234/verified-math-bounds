import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source0 : OrdinarySource := .rule 16 0 (.bridge ⟨#[65504], #[], #[], 65535, 31, #[], #[], [0]⟩ d0 d1 d4 d8)
theorem checked0 : source0.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1 : OrdinarySource := .rule 16 0 (.bridge ⟨#[65528], #[], #[], 65535, 7, #[], #[], [0]⟩ d0 d9 d4 d13)
theorem checked1 : source1.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source2 : OrdinarySource := .rule 10 0 (.bridge ⟨#[513,257,33,17,9,5,3], #[], #[513,257,33,17,9,5,3], 992, 193, #[], #[[0],[1],[2],[3],[4],[5],[6]], [0, 1, 2]⟩ d14 d15 d17 d20)
theorem checked2 : source2.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source3 : OrdinarySource := .rule 11 0 (.bridge ⟨#[1026,514,258,130,66,34,18,10,6], #[130,66,34,18,10,6], #[1026,514,258,130,66,34,18,10,6], 3, 3, #[[3],[4],[5],[6],[7],[8]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8]], []⟩ d21 d22 d25 d28)
theorem checked3 : source3.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source4 : OrdinarySource := .rule 12 0 (.bridge ⟨#[3855,128,64,32,31], #[3855,159,95,63], #[], 15, 16, #[[0],[1,4],[2,4],[3,4]], #[], [4]⟩ d29 d30 d37 d50)
theorem checked4 : source4.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
