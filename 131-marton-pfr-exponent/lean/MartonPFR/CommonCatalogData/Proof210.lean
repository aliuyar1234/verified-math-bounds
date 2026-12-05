import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1050 : OrdinarySource := .rule 6 0 (.revcond ⟨#[28], #[], 63, 0, #[], []⟩ d9485 d9486 d9482 d9487)
theorem checked1050 : source1050.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1051 : OrdinarySource := .rule 9 0 (.revcond ⟨#[7], #[], 504, 7, #[], [0]⟩ d9491 d6862 d9488 d6865)
theorem checked1051 : source1051.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1052 : OrdinarySource := .rule 12 0 (.sub ⟨#[1025,513,257,129,65,33,17,9,5,3], #[2049,513,257,129,65,33,17,9,5,3], #[513,257,129,65,33,17,9,5,3], #[2049,1025,513,257,129,65,33,17,9,5,3], #[[1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[0],[],[],[],[],[],[],[],[],[],[]]⟩ d9492 d9493 d9494 d1266)
theorem checked1052 : source1052.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1053 : OrdinarySource := .inverse (.mix 1 1 d1963 d9514 d7409 d9502 d9510)
theorem checked1053 : source1053.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1054 : OrdinarySource := .rule 9 0 (.revcond ⟨#[130,66,32,18,10,6,1], #[131,99,19,11,7], 259, 0, #[[0,6],[1,2,6],[3,6],[4,6],[5,6]], []⟩ d9524 d9525 d9521 d9528)
theorem checked1054 : source1054.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
