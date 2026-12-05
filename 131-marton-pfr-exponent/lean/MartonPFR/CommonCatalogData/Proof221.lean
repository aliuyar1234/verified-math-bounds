import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1105 : OrdinarySource := .rule 8 0 (.bridge ⟨#[130,66,34,18,10,6], #[], #[130,66,34,18,10,6], 5, 3, #[], #[[0],[1],[2],[3],[4],[5]], [5]⟩ d9881 d1189 d4277 d1188)
theorem checked1105 : source1105.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1106 : OrdinarySource := .rule 17 0 (.sub ⟨#[96483,49152,1028,516,260,20,12], #[81920,49152,14823,1280,768,20,12], #[96743,49152,1280,768,20,12], #[81920,49152,14563,1028,516,260,20,12], #[[0,4],[1],[2,4],[3,4],[5],[6]], #[[0,2],[1],[3],[4],[5],[6]], #[[],[1],[0],[2],[3],[4],[5],[6]], #[[0],[],[0],[],[],[],[],[]]⟩ d9884 d9886 d9887 d9890)
theorem checked1106 : source1106.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1107 : OrdinarySource := .rule 14 0 (.cond ⟨#[14720,1280,121,5,3], #[14720,1280,5,3], 185, 121, #[[0],[1],[3],[4]], [2]⟩ d9891 d9900)
theorem checked1107 : source1107.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1108 : OrdinarySource := .rule 14 0 (.cond ⟨#[14720,1280,768,121,5,3], #[14720,768,121,5,3], 185, 0, #[[0],[2],[3],[4],[5]], []⟩ d4862 d9901)
theorem checked1108 : source1108.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1109 : OrdinarySource := .rule 8 0 (.cond ⟨#[195,32,18,10,6], #[227,18,10,6], 1, 0, #[[0,1],[2],[3],[4]], []⟩ d9910 d4908)
theorem checked1109 : source1109.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
