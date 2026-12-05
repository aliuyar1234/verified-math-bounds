import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source700 : OrdinarySource := .rule 18 0 (.revcond ⟨#[253952,7168,768,255], #[253952,7423,1023], 24576, 255, #[[0],[1,3],[2,3]], [3]⟩ d6856 d6857 d6853 d6861)
theorem checked700 : source700.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source701 : OrdinarySource := .rule 15 0 (.add (.cond ⟨#[], #[], 32767, 0, #[], []⟩ d5165 d5165) (.revcond ⟨#[16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[], 1, 32766, #[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩ d5035 d5165 d5034 d5167))
theorem checked701 : source701.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source702 : OrdinarySource := .rule 9 0 (.add (.cond ⟨#[], #[], 511, 0, #[], []⟩ d6862 d6862) (.revcond ⟨#[256,128,64,32,16,8,4,2], #[], 1, 510, #[], [0, 1, 2, 3, 4, 5, 6, 7]⟩ d6864 d6862 d6863 d6865))
theorem checked702 : source702.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source703 : OrdinarySource := .rule 7 0 (.add (.cond ⟨#[115,10,6], #[], 1, 0, #[], []⟩ d5869 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked703 : source703.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source704 : OrdinarySource := .rule 8 0 (.add (.cond ⟨#[227,18,10,6], #[], 1, 0, #[], []⟩ d4908 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked704 : source704.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
