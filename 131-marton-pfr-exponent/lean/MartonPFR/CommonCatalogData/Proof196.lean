import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source980 : OrdinarySource := .rule 28 0 (.cond ⟨#[134217728,67108864,33554432,33554431], #[268435455], 1, 0, #[[0,1,2,3]], []⟩ d8974 d5270)
theorem checked980 : source980.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source981 : OrdinarySource := .rule 31 0 (.cond ⟨#[2147483645,2], #[2147483647], 1, 0, #[[0,1]], []⟩ d8983 d5268)
theorem checked981 : source981.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source982 : OrdinarySource := .rule 7 0 (.cond ⟨#[88,38,1], #[88,39], 31, 0, #[[0],[1,2]], []⟩ d8993 d5024)
theorem checked982 : source982.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source983 : OrdinarySource := .rule 10 0 (.revcond ⟨#[193,49,9,5,3], #[49,9,5,3], 768, 193, #[[1],[2],[3],[4]], [0]⟩ d8999 d9000 d8996 d9003)
theorem checked983 : source983.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source984 : OrdinarySource := .rule 4 0 (.add (.cond ⟨#[], #[], 14, 0, #[], []⟩ d9004 d9004) (.revcond ⟨#[8,4], #[], 2, 12, #[], [0, 1]⟩ d9006 d9004 d9005 d9007))
theorem checked984 : source984.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
