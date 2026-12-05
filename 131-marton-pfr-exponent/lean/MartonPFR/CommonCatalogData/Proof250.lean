import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1250 : OrdinarySource := .rule 12 0 (.revcond ⟨#[2049,1025,513,257,65,33,17,9,5,3], #[2049,1025,513,257,80,48,9,5,3], 129, 0, #[[0],[1],[2],[3],[4,6],[5,6],[7],[8],[9]], []⟩ d10859 d10868 d10870 d10865)
theorem checked1250 : source1250.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1251 : OrdinarySource := .rule 6 0 (.revcond ⟨#[30,1], #[31], 47, 0, #[[0,1]], []⟩ d10876 d10877 d10873 d10878)
theorem checked1251 : source1251.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1252 : OrdinarySource := .rule 19 0 (.revcond ⟨#[393216,131071], #[524287], 65535, 393216, #[[0,1]], [0]⟩ d10886 d10892 d10883 d10889)
theorem checked1252 : source1252.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1253 : OrdinarySource := .rule 9 0 (.revcond ⟨#[494,1], #[495], 31, 0, #[[0,1]], []⟩ d10900 d7035 d10897 d7037)
theorem checked1253 : source1253.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1254 : OrdinarySource := .rule 10 0 (.bridge ⟨#[515,259], #[768], #[], 511, 252, #[[0,1]], #[], [1]⟩ d10901 d10902 d10904 d10908)
theorem checked1254 : source1254.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
