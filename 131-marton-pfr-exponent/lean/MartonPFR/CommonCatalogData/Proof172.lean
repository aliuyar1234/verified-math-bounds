import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source860 : OrdinarySource := .rule 19 0 (.sub ⟨#[524286,1], #[524285,2], #[524287], #[524284,2,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d8033 d8035 d8036 d8038)
theorem checked860 : source860.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source861 : OrdinarySource := .inverse (.mix 1 0 d8051 d8051 d8046 d8046 d8046)
theorem checked861 : source861.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source862 : OrdinarySource := .rule 19 0 (.bridge ⟨#[262145,131073,65537,32769,16385,65,33,17,9,5,3], #[262145,131073,65537,32769,16385,65,33,17,9,5,3], #[113,15], 1, 1, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], #[[5,6,7],[8,9,10]], []⟩ d8052 d8053 d8059 d8059)
theorem checked862 : source862.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source863 : OrdinarySource := .rule 15 0 (.sub ⟨#[18425,8192,4096,2048,5,3], #[20472,10240,6144,4,2,1], #[20473,10240,6144,5,3], #[18424,8192,4096,2048,4,2,1], #[[0,3],[1,3],[2,3],[4],[5]], #[[0,5],[1],[2],[3,5],[4,5]], #[[3],[1],[2],[3],[0,3,4],[0,3,5],[0,3]], #[[0],[],[],[],[0],[0],[0]]⟩ d8062 d8065 d8066 d8071)
theorem checked863 : source863.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source864 : OrdinarySource := .rule 21 0 (.sub ⟨#[2095103,2048], #[2097150,1], #[2097151], #[2095102,2048,1], #[[0,1]], #[[0,1]], #[[1],[1],[0,1]], #[[0],[],[0]]⟩ d8073 d8075 d8076 d8078)
theorem checked864 : source864.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
