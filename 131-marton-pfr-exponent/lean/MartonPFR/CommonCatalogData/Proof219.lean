import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1095 : OrdinarySource := .rule 11 0 (.sub ⟨#[1025,513,257,129,65,33,17,9,5], #[1026,514,258,130,66,34,18,10,6], #[1028,516,260,132,68,36,20,12], #[1025,513,257,129,65,33,17,9,5,3], #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8]], #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[0]], #[[],[],[],[],[],[],[],[],[],[0]]⟩ d9812 d26 d9813 d27)
theorem checked1095 : source1095.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1096 : OrdinarySource := .rule 12 0 (.revcond ⟨#[4094,1], #[4095], 2, 4094, #[[0,1]], [0]⟩ d9817 d9819 d6474 d9818)
theorem checked1096 : source1096.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1097 : OrdinarySource := .rule 15 0 (.bridge ⟨#[127], #[], #[], 32767, 32640, #[], #[], [0]⟩ d5165 d9820 d5167 d9824)
theorem checked1097 : source1097.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1098 : OrdinarySource := .rule 24 11184810 (.cond ⟨#[8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2049,1025,513,257,129,65,33,17,9,5,3], #[8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2050,1026,514,258,130,66,34,18,10,6], 4097, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11,21],[12,21],[13,21],[14,21],[15,21],[16,21],[17,21],[18,21],[19,21],[20,21]], []⟩ d3386 d9832)
theorem checked1098 : source1098.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1099 : OrdinarySource := .rule 24 11184810 (.revcond ⟨#[8388608,2097152,524288,131072,32768,8192,2048,512,128,32,8,2], #[8388610,2097154,524290,131074,32770,8194,2050,514,130,34,10], 1, 2, #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11]], [11]⟩ d9845 d9846 d9844 d9849)
theorem checked1099 : source1099.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
