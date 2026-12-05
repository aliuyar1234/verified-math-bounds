import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1205 : OrdinarySource := .rule 14 0 (.cond ⟨#[2048,1024,512,256,36,20,12], #[2304,1280,768,36,20,12], 12487, 256, #[[0,3],[1,3],[2,3],[4],[5],[6]], [3]⟩ d10497 d10498)
theorem checked1205 : source1205.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1206 : OrdinarySource := .rule 20 0 (.sub ⟨#[524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5], #[524290,262146,131074,65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12], #[524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[[0,17],[1,17],[2,17],[3,17],[4,17],[5,17],[6,17],[7,17],[8,17],[9,17],[10,17],[11,17],[12,17],[13,17],[14,17],[15,17],[16,17]], #[[0,17],[1,17],[2,17],[3,17],[4,17],[5,17],[6,17],[7,17],[8,17],[9,17],[10,17],[11,17],[12,17],[13,17],[14,17],[15,17],[16,17]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[0]], #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0]]⟩ d10499 d8203 d10500 d2729)
theorem checked1206 : source1206.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1207 : OrdinarySource := .rule 30 0 (.sub ⟨#[939524096,134217727], #[956301311,117440512], #[1073741823], #[939524096,117440512,16777215], #[[0,1]], #[[0,1]], #[[0],[0,1],[0]], #[[],[0],[0]]⟩ d10503 d10506 d4689 d10509)
theorem checked1207 : source1207.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1208 : OrdinarySource := .inverse (.mix 1 1 d2024 d10529 d7759 d10518 d10528)
theorem checked1208 : source1208.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1209 : OrdinarySource := .rule 10 0 (.cond ⟨#[1009,8,4,2], #[1023], 1, 0, #[[0,1,2,3]], []⟩ d10537 d4767)
theorem checked1209 : source1209.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
