import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1080 : OrdinarySource := .rule 31 0 (.cond ⟨#[1073741824,536870912,268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,2097151], #[2147483647], 1, 0, #[[0,1,2,3,4,5,6,7,8,9,10]], []⟩ d9726 d5268)
theorem checked1080 : source1080.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1081 : OrdinarySource := .rule 16 0 (.cond ⟨#[32768,16384,8192,4096,4095], #[65535], 1, 0, #[[0,1,2,3,4]], []⟩ d9737 d5279)
theorem checked1081 : source1081.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1082 : OrdinarySource := .rule 31 0 (.sub ⟨#[2080374783,67108864], #[2147483646,1], #[2147483647], #[2080374782,67108864,1], #[[0,1]], #[[0,1]], #[[1],[1],[0,1]], #[[0],[],[0]]⟩ d9739 d5327 d5325 d9741)
theorem checked1082 : source1082.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1083 : OrdinarySource := .rule 10 0 (.cond ⟨#[1022,1], #[1023], 2, 0, #[[0,1]], []⟩ d9746 d9747)
theorem checked1083 : source1083.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1084 : OrdinarySource := .rule 16 0 (.cond ⟨#[32768,16384,8192,4096,2048,2047], #[65535], 1, 0, #[[0,1,2,3,4,5]], []⟩ d9759 d5279)
theorem checked1084 : source1084.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
