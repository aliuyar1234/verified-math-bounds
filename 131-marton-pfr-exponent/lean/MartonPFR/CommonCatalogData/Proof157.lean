import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source785 : OrdinarySource := .rule 7 0 (.bridge ⟨#[64,32,16,8,4,2], #[66,34,18,10,6], #[], 3, 1, #[[0,5],[1,5],[2,5],[3,5],[4,5]], #[], [5]⟩ d1803 d56 d1802 d7469)
theorem checked785 : source785.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source786 : OrdinarySource := .rule 26 0 (.sub ⟨#[67106815,2048], #[67108862,1], #[67108863], #[67106814,2048,1], #[[0,1]], #[[0,1]], #[[1],[1],[0,1]], #[[0],[],[0]]⟩ d7471 d7473 d7474 d7476)
theorem checked786 : source786.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source787 : OrdinarySource := .rule 8 0 (.cond ⟨#[129,65,56,7], #[129,65,7], 9, 0, #[[0],[1],[3]], []⟩ d7477 d7478)
theorem checked787 : source787.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source788 : OrdinarySource := .rule 14 0 (.cond ⟨#[14464,1024,512,256,120,4,2,1], #[14720,1280,768,121,5,3], 185, 0, #[[0,3],[1,3],[2,3],[4,7],[5,7],[6,7]], []⟩ d7494 d4862)
theorem checked788 : source788.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source789 : OrdinarySource := .rule 9 0 (.cond ⟨#[271,192,63], #[271,255], 256, 0, #[[0],[1,2]], []⟩ d7506 d367)
theorem checked789 : source789.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
