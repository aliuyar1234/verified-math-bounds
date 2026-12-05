import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source800 : OrdinarySource := .rule 24 0 (.add (.cond ⟨#[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[], 1, 0, #[], []⟩ d530 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked800 : source800.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source801 : OrdinarySource := .rule 12 0 (.sub ⟨#[2559,1535,1023], #[2048,1024,512], #[2560,1536], #[2048,1024,512,511], #[[0,2],[1,2]], #[[0,2],[1,2]], #[[],[0,1],[0,2],[0]], #[[0],[0],[0],[0]]⟩ d1298 d545 d1642 d7593)
theorem checked801 : source801.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source802 : OrdinarySource := .rule 10 0 (.sub ⟨#[967,36,20,12], #[32,16,8,4], #[36,20,12], #[963,32,16,8,4], #[[1],[2],[3]], #[[0,3],[1,3],[2,3]], #[[0,1],[],[1,2],[1,3],[1]], #[[0],[0],[0],[0],[0]]⟩ d7594 d5055 d7595 d7598)
theorem checked802 : source802.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source803 : OrdinarySource := .rule 16 0 (.revcond ⟨#[127], #[], 65408, 127, #[], [0]⟩ d7605 d0 d7602 d4)
theorem checked803 : source803.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source804 : OrdinarySource := .rule 24 0 (.revcond ⟨#[16777213,2], #[16777215], 1, 0, #[[0,1]], []⟩ d7614 d5265 d7610 d7160)
theorem checked804 : source804.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
