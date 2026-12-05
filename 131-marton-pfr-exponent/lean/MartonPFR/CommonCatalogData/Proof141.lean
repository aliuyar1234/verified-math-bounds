import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source705 : OrdinarySource := .rule 9 0 (.add (.cond ⟨#[271,255], #[], 15, 271, #[], [0]⟩ d366 d356) (.revcond ⟨#[], #[], 256, 0, #[], []⟩ d356 d356 d846 d846))
theorem checked705 : source705.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source706 : OrdinarySource := .rule 7 0 (.add (.cond ⟨#[67,35,19,15], #[], 3, 67, #[], [0]⟩ d6866 d1021) (.revcond ⟨#[], #[], 64, 0, #[], []⟩ d1021 d1021 d1020 d1020))
theorem checked706 : source706.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source707 : OrdinarySource := .rule 9 0 (.sub ⟨#[319,191,127], #[256,128,64], #[320,192], #[256,128,64,63], #[[0,2],[1,2]], #[[0,2],[1,2]], #[[],[0,1],[0,2],[0]], #[[0],[0],[0],[0]]⟩ d5441 d336 d6867 d6870)
theorem checked707 : source707.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source708 : OrdinarySource := .rule 14 0 (.sub ⟨#[8195,4099,2051,1027,771,131,67,35,19,11,7], #[8192,4096,2048,1024,128,64,32,16,8,4,2,1], #[8195,4099,2051,1027,131,67,35,19,11,7], #[8192,4096,2048,1024,768,128,64,32,16,8,4,2,1], #[[0],[1],[2],[3],[5],[6],[7],[8],[9],[10]], #[[0,10,11],[1,10,11],[2,10,11],[3,10,11],[4,10,11],[5,10,11],[6,10,11],[7,10,11],[8,10,11],[9,10,11]], #[[],[0,1],[0,2],[0,3],[0,4],[0,5],[0,6],[0,7],[0,8],[0,9],[0,10],[],[0]], #[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[10],[0,10]]⟩ d6871 d6874 d6875 d6879)
theorem checked708 : source708.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source709 : OrdinarySource := .rule 10 0 (.revcond ⟨#[1], #[], 1022, 1, #[], [0]⟩ d6881 d6882 d6880 d6883)
theorem checked709 : source709.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
