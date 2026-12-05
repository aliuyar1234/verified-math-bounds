import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source260 : OrdinarySource := .rule 8 170 (.bridge ⟨#[229,21,15], #[240,15], #[], 85, 64, #[[0,1],[2]], #[], [1]⟩ d3030 d1021 d3035 d3039)
theorem checked260 : source260.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source261 : OrdinarySource := .rule 13 2730 (.bridge ⟨#[5377,85], #[5377,85], #[], 1, 1, #[[0],[1]], #[], []⟩ d3040 d56 d3046 d3046)
theorem checked261 : source261.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source262 : OrdinarySource := .rule 6 42 (.bridge ⟨#[62,1], #[63], #[], 3, 2, #[[0,1]], #[], [1]⟩ d3047 d831 d3052 d3056)
theorem checked262 : source262.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source263 : OrdinarySource := .rule 16 43690 (.sub ⟨#[38913,20480,14337,1025,673,257,65,17,9,5,3], #[36864,20480,12288,2049,1025,257,65,17,9,5,3], #[38913,20480,14337,1025,257,65,17,9,5,3], #[36864,20480,12288,2049,1025,673,257,65,17,9,5,3], #[[0],[1],[2],[3],[5],[6],[7],[8],[9],[10]], #[[0,3],[1],[2,3],[4],[5],[6],[7],[8],[9],[10]], #[[],[1],[0,2],[0],[3],[4],[5],[6],[7],[8],[9],[10]], #[[0],[],[0],[0],[],[],[],[],[],[],[],[]]⟩ d3057 d3060 d3061 d3063)
theorem checked263 : source263.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source264 : OrdinarySource := .rule 15 10922 (.sub ⟨#[28675,2050,1026,514,258,130,66,34,18,10,6], #[28672,2049,1025,513,257,129,65,33,9,3], #[28675,2050,1026,514,258,130,66,34,10], #[28672,2049,1025,513,257,129,65,33,17,9,5,3], #[[0],[1],[2],[3],[4],[5],[6],[7],[9]], #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]], #[[],[0,1],[0,2],[0,3],[0,4],[0,5],[0,6],[0,7],[0,8],[0,9],[0,10],[0]], #[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]]⟩ d3064 d3067 d3068 d3070)
theorem checked264 : source264.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
