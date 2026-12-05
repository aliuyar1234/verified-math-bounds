import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source940 : OrdinarySource := .rule 10 0 (.revcond ⟨#[256,192,56,7], #[263,199,63], 512, 7, #[[0,3],[1,3],[2,3]], [3]⟩ d8703 d6927 d8702 d6930)
theorem checked940 : source940.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source941 : OrdinarySource := .rule 12 0 (.revcond ⟨#[4032], #[], 63, 4032, #[], [0]⟩ d8707 d5149 d8704 d5150)
theorem checked941 : source941.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source942 : OrdinarySource := .rule 30 0 (.revcond ⟨#[1073741767,55], #[1073741767], 8, 55, #[[0]], [1]⟩ d8711 d8712 d8710 d8715)
theorem checked942 : source942.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source943 : OrdinarySource := .rule 30 0 (.revcond ⟨#[1073741767], #[], 63, 0, #[], []⟩ d8712 d8716 d8715 d8718)
theorem checked943 : source943.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source944 : OrdinarySource := .rule 16 0 (.revcond ⟨#[15], #[], 65520, 15, #[], [0]⟩ d8723 d0 d8720 d4)
theorem checked944 : source944.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
