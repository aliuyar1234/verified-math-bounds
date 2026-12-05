import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1090 : OrdinarySource := .rule 14 0 (.revcond ⟨#[11264,7168,1023], #[12288,1023], 3583, 7168, #[[0,1],[2]], [1]⟩ d9778 d9782 d9781 d9785)
theorem checked1090 : source1090.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1091 : OrdinarySource := .rule 5 0 (.revcond ⟨#[13,2], #[15], 17, 0, #[[0,1]], []⟩ d9793 d5102 d9790 d5105)
theorem checked1091 : source1091.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1092 : OrdinarySource := .rule 12 0 (.revcond ⟨#[4093,2], #[4095], 1, 0, #[[0,1]], []⟩ d9798 d4967 d9794 d9799)
theorem checked1092 : source1092.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1093 : OrdinarySource := .rule 7 0 (.revcond ⟨#[47,31], #[31], 79, 47, #[[1]], [0]⟩ d7575 d9801 d7577 d9800)
theorem checked1093 : source1093.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1094 : OrdinarySource := .rule 17 0 (.cond ⟨#[131068,2,1], #[131071], 65535, 0, #[[0,1,2]], []⟩ d9810 d9811)
theorem checked1094 : source1094.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
