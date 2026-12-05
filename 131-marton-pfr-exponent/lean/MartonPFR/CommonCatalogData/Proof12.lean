import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source60 : OrdinarySource := .rule 3 0 (.cond ⟨#[7], #[], 1, 0, #[], []⟩ d508 d56)
theorem checked60 : source60.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source61 : OrdinarySource := .rule 12 0 (.cond ⟨#[769,193,33,17,9,5,3], #[193,33,17,9,5,3], 3073, 0, #[[1],[2],[3],[4],[5],[6]], []⟩ d472 d509)
theorem checked61 : source61.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source62 : OrdinarySource := .rule 17 0 (.cond ⟨#[79872,40960,24576,2047], #[81919,40960,24576], 511, 79872, #[[0,3],[1],[2]], [0]⟩ d520 d527)
theorem checked62 : source62.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source63 : OrdinarySource := .rule 14 0 (.cond ⟨#[8193,4097,2049,1025,513,257,192,33,17,9,5,3], #[8194,4098,2050,1026,514,258,34,18,10,6], 65, 195, #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[7,11],[8,11],[9,11],[10,11]], [6, 11]⟩ d528 d529)
theorem checked63 : source63.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source64 : OrdinarySource := .rule 24 0 (.cond ⟨#[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[8650752,4456448,2359296,1310720,786432,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 1, 0, #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22]], []⟩ d530 d554)
theorem checked64 : source64.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
