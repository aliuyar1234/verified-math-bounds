import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source480 : OrdinarySource := .rule 16 0 (.cond ⟨#[58112,4608,2560,1536,241,9,5,3], #[58112,2560,1536,10,6], 369, 58353, #[[0],[2],[3],[5,7],[6,7]], [0, 4]⟩ d4990 d4999)
theorem checked480 : source480.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source481 : OrdinarySource := .rule 7 0 (.cond ⟨#[65,33,28,3], #[65,33,3], 5, 0, #[[0],[1],[3]], []⟩ d5000 d5001)
theorem checked481 : source481.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source482 : OrdinarySource := .rule 17 0 (.cond ⟨#[7695,271,255], #[271,255], 130560, 7695, #[[1],[2]], [0]⟩ d5007 d5008)
theorem checked482 : source482.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source483 : OrdinarySource := .rule 13 0 (.cond ⟨#[8160,31], #[8160], 481, 0, #[[0]], []⟩ d5009 d5010)
theorem checked483 : source483.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source484 : OrdinarySource := .rule 14 0 (.cond ⟨#[8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[8196,4100,2052,1028,516,260,132,68,36,20,12], 5, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], []⟩ d5011 d754)
theorem checked484 : source484.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
