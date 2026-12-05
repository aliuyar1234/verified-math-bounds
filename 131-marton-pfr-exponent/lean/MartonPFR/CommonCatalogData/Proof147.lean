import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source735 : OrdinarySource := .rule 16 0 (.revcond ⟨#[61166,4096,256,16,1], #[65535], 255, 0, #[[0,1,2,3,4]], []⟩ d7068 d55 d7064 d60)
theorem checked735 : source735.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source736 : OrdinarySource := .rule 8 0 (.revcond ⟨#[65,32,17,9,5,3], #[97,17,9,5,3], 129, 0, #[[0,1],[2],[3],[4],[5]], []⟩ d7076 d7077 d7073 d7080)
theorem checked736 : source736.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source737 : OrdinarySource := .rule 16 0 (.revcond ⟨#[65529,4,2], #[65535], 1, 0, #[[0,1,2]], []⟩ d7089 d5279 d7085 d7092)
theorem checked737 : source737.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source738 : OrdinarySource := .rule 7 0 (.revcond ⟨#[66,34,18,10,6], #[72,40,24,6], 3, 0, #[[0,3],[1,3],[2,3],[4]], []⟩ d1803 d7098 d1802 d7095)
theorem checked738 : source738.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source739 : OrdinarySource := .rule 7 0 (.revcond ⟨#[68,36,20,12,2], #[70,38,22,14], 7, 0, #[[0,4],[1,4],[2,4],[3,4]], []⟩ d7106 d7107 d7103 d7110)
theorem checked739 : source739.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
