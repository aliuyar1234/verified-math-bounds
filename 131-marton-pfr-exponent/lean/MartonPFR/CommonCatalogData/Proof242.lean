import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1210 : OrdinarySource := .rule 28 0 (.cond ⟨#[134217728,67108864,33554432,16777216,8388608,4194304,4194303], #[268435455], 1, 0, #[[0,1,2,3,4,5,6]], []⟩ d10549 d5270)
theorem checked1210 : source1210.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1211 : OrdinarySource := .rule 9 0 (.cond ⟨#[497,8,4,2], #[511], 1, 0, #[[0,1,2,3]], []⟩ d10557 d8926)
theorem checked1211 : source1211.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1212 : OrdinarySource := .rule 16 0 (.revcond ⟨#[1], #[], 65534, 1, #[], [0]⟩ d10559 d0 d10558 d4)
theorem checked1212 : source1212.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1213 : OrdinarySource := .rule 11 0 (.revcond ⟨#[2045,2], #[2047], 1, 0, #[[0,1]], []⟩ d8579 d5266 d8575 d10560)
theorem checked1213 : source1213.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1214 : OrdinarySource := .rule 8 0 (.sub ⟨#[197,57,3], #[133,64,3], #[197,3], #[133,64,57,3], #[[0],[2]], #[[0,1],[2]], #[[],[0],[1],[2]], #[[0],[0],[],[]]⟩ d10561 d10563 d10564 d10249)
theorem checked1214 : source1214.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
