import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source440 : OrdinarySource := .rule 32 0 (.sub ⟨#[4227858431,67108864], #[4294967294,1], #[4294967295], #[4227858430,67108864,1], #[[0,1]], #[[0,1]], #[[1],[1],[0,1]], #[[0],[],[0]]⟩ d4746 d4748 d1596 d4750)
theorem checked440 : source440.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source441 : OrdinarySource := .rule 9 0 (.sub ⟨#[449,32,31], #[481,29,2], #[481,31], #[449,32,29,2], #[[0,1],[2]], #[[0],[1,2]], #[[0],[1],[],[2]], #[[],[],[1],[1]]⟩ d4752 d4754 d4755 d4758)
theorem checked441 : source441.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source442 : OrdinarySource := .rule 6 0 (.sub ⟨#[49,8,7], #[57,5,2], #[57,7], #[49,8,5,2], #[[0,1],[2]], #[[0],[1,2]], #[[0],[1],[],[2]], #[[],[],[1],[1]]⟩ d4760 d4762 d1838 d4765)
theorem checked442 : source442.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source443 : OrdinarySource := .rule 10 0 (.cond ⟨#[1021], #[], 1, 0, #[], []⟩ d4766 d56)
theorem checked443 : source443.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source444 : OrdinarySource := .rule 10 0 (.cond ⟨#[1023], #[], 1, 0, #[], []⟩ d4767 d56)
theorem checked444 : source444.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
