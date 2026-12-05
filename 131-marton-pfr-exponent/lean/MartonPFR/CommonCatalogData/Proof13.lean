import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source65 : OrdinarySource := .rule 27 0 (.cond ⟨#[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[8650752,4456448,2359296,1310720,786432,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 117440513, 0, #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22]], []⟩ d555 d564)
theorem checked65 : source65.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source66 : OrdinarySource := .rule 24 0 (.cond ⟨#[8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2049,1025,513,257,129,65,33,17,9,5,3], #[8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2050,1026,514,258,130,66,34,18,10,6], 4097, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11,21],[12,21],[13,21],[14,21],[15,21],[16,21],[17,21],[18,21],[19,21],[20,21]], []⟩ d565 d574)
theorem checked66 : source66.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source67 : OrdinarySource := .rule 14 0 (.cond ⟨#[8703,4607,3584], #[8703,4607], 1023, 0, #[[0],[1]], []⟩ d575 d576)
theorem checked67 : source67.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source68 : OrdinarySource := .rule 7 0 (.cond ⟨#[96,25,5,3], #[25,5,3], 33, 0, #[[1],[2],[3]], []⟩ d577 d578)
theorem checked68 : source68.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source69 : OrdinarySource := .rule 10 0 (.cond ⟨#[960,49,15], #[960,15], 1, 0, #[[0],[2]], []⟩ d591 d598)
theorem checked69 : source69.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
