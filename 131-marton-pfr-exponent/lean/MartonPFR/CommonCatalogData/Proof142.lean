import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source710 : OrdinarySource := .rule 12 0 (.revcond ⟨#[1024,512,256,128,64,32,16,8,4,2,1], #[], 4095, 0, #[], []⟩ d6885 d5149 d6884 d5150)
theorem checked710 : source710.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source711 : OrdinarySource := .rule 7 0 (.revcond ⟨#[115,10,6], #[117,12], 1, 117, #[[0,2],[1,2]], [0, 2]⟩ d5869 d6892 d5868 d6889)
theorem checked711 : source711.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source712 : OrdinarySource := .rule 9 0 (.revcond ⟨#[130,64,34,22,8,1], #[131,99,31], 259, 0, #[[0,5],[1,2,5],[3,4,5]], []⟩ d6903 d848 d6900 d851)
theorem checked712 : source712.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source713 : OrdinarySource := .rule 9 0 (.revcond ⟨#[131,99,31], #[224], 259, 99, #[[0,1]], [1]⟩ d848 d6904 d851 d6905)
theorem checked713 : source713.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source714 : OrdinarySource := .rule 8 0 (.revcond ⟨#[25,4,3], #[29,3], 225, 0, #[[0,1],[2]], []⟩ d6618 d6619 d6615 d6907)
theorem checked714 : source714.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
