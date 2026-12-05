import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1135 : OrdinarySource := .rule 8 0 (.sub ⟨#[129,65,33,31], #[142,78,46,16], #[158,94,62], #[129,65,33,16,15], #[[0,3],[1,3],[2,3]], #[[0,3],[1,3],[2,3]], #[[0],[1],[2],[0,3],[0]], #[[],[],[],[0],[0]]⟩ d5358 d10061 d5357 d10063)
theorem checked1135 : source1135.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1136 : OrdinarySource := .rule 6 0 (.sub ⟨#[35,27,4], #[39,16,15], #[39,31], #[35,16,11,4], #[[0,2],[1,2]], #[[0],[1,2]], #[[0],[],[1],[2]], #[[],[1],[1],[]]⟩ d6938 d9122 d9130 d9125)
theorem checked1136 : source1136.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1137 : OrdinarySource := .rule 9 0 (.sub ⟨#[510,1], #[505,6], #[511], #[504,6,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d5745 d10065 d5443 d9416)
theorem checked1137 : source1137.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1138 : OrdinarySource := .rule 7 0 (.sub ⟨#[95,35], #[108,16], #[124], #[79,35,16], #[[0,1]], #[[0,1]], #[[1],[1],[0,1]], #[[0],[],[0]]⟩ d10066 d6518 d5329 d10067)
theorem checked1138 : source1138.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1139 : OrdinarySource := .rule 22 0 (.bridge ⟨#[2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[2097154,1048578,524290,262146,131074,65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[], 3, 1, #[[0,20],[1,20],[2,20],[3,20],[4,20],[5,20],[6,20],[7,20],[8,20],[9,20],[10,20],[11,20],[12,20],[13,20],[14,20],[15,20],[16,20],[17,20],[18,20],[19,20]], #[], [20]⟩ d10068 d56 d10069 d10076)
theorem checked1139 : source1139.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
