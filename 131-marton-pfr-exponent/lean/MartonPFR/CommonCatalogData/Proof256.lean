import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1280 : OrdinarySource := .rule 31 0 (.cond ⟨#[1073741824,536870912,268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,32767], #[2147483647], 1, 0, #[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]], []⟩ d11082 d5268)
theorem checked1280 : source1280.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1281 : OrdinarySource := .rule 10 0 (.cond ⟨#[992,31], #[1023], 15, 992, #[[0,1]], [0]⟩ d11087 d11093)
theorem checked1281 : source1281.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1282 : OrdinarySource := .rule 12 0 (.cond ⟨#[4089,4,2], #[4095], 1, 0, #[[0,1,2]], []⟩ d11101 d4967)
theorem checked1282 : source1282.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1283 : OrdinarySource := .rule 8 0 (.revcond ⟨#[252,2], #[254], 7, 0, #[[0,1]], []⟩ d11107 d11108 d11104 d11110)
theorem checked1283 : source1283.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1284 : OrdinarySource := .rule 8 0 (.revcond ⟨#[254], #[], 7, 0, #[], []⟩ d11108 d11111 d11110 d11112)
theorem checked1284 : source1284.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
