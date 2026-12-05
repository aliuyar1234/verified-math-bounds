import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source505 : OrdinarySource := .rule 4 0 (.revcond ⟨#[6,1], #[7], 8, 1, #[[0,1]], [1]⟩ d5198 d5199 d5195 d5202)
theorem checked505 : source505.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source506 : OrdinarySource := .rule 13 0 (.revcond ⟨#[512,256,128,10,6], #[640,384,10,6], 7283, 128, #[[0,2],[1,2],[3],[4]], [2]⟩ d5212 d5213 d5209 d5217)
theorem checked506 : source506.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source507 : OrdinarySource := .rule 14 0 (.revcond ⟨#[8192,1280,768,20,12], #[1280,768,20,12], 6631, 8192, #[[1],[2],[3],[4]], [0]⟩ d5226 d5227 d5223 d5229)
theorem checked507 : source507.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source508 : OrdinarySource := .rule 24 0 (.revcond ⟨#[16773120,4032,63], #[16773120,4095], 258048, 63, #[[0],[1,2]], [2]⟩ d5242 d5243 d5239 d5247)
theorem checked508 : source508.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source509 : OrdinarySource := .rule 10 0 (.revcond ⟨#[768,5,3], #[5,3], 249, 768, #[[1],[2]], [0]⟩ d5255 d5256 d5252 d5258)
theorem checked509 : source509.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
