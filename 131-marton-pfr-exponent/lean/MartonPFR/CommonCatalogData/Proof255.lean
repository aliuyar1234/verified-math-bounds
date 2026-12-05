import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1275 : OrdinarySource := .rule 9 0 (.cond ⟨#[495,31], #[31], 480, 495, #[[1]], [0]⟩ d11023 d11024)
theorem checked1275 : source1275.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1276 : OrdinarySource := .rule 33 0 (.cond ⟨#[8053129216,503382016,31522816,2031616,61440,3840,240,8,4,2,1], #[8053129231,503382031,31522831,2031631,61455,3855,255], 65536, 0, #[[0,7,8,9,10],[1,7,8,9,10],[2,7,8,9,10],[3,7,8,9,10],[4,7,8,9,10],[5,7,8,9,10],[6,7,8,9,10]], []⟩ d11037 d10909)
theorem checked1276 : source1276.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1277 : OrdinarySource := .rule 8 0 (.revcond ⟨#[16,8,4,2], #[18,10,6], 225, 2, #[[0,3],[1,3],[2,3]], [3]⟩ d11041 d11042 d11038 d11043)
theorem checked1277 : source1277.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1278 : OrdinarySource := .rule 24 0 (.revcond ⟨#[9437184,5242880,3145728,71939,39171,22787,1280,768,231,20,12], #[9437184,5242880,3145728,81920,49152,1280,768,231,20,12], 1997059, 0, #[[0],[1],[2],[3,5],[4,5],[6],[7],[8],[9],[10]], []⟩ d11050 d11051 d11047 d11055)
theorem checked1278 : source1278.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1279 : OrdinarySource := .rule 24 0 (.revcond ⟨#[9437184,5242880,3145728,81920,49152,1280,768,231,20,12], #[9437184,5242880,3145728,81920,49152,1280,768,20,12], 1997059, 0, #[[0],[1],[2],[3],[4],[5],[6],[8],[9]], []⟩ d11051 d11063 d11055 d11059)
theorem checked1279 : source1279.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
