import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1140 : OrdinarySource := .rule 12 0 (.bridge ⟨#[3328,767], #[4095], #[], 255, 512, #[[0,1]], #[], [1]⟩ d10077 d6824 d10078 d10084)
theorem checked1140 : source1140.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1141 : OrdinarySource := .rule 7 0 (.cond ⟨#[113,14], #[127], 1, 0, #[[0,1]], []⟩ d10091 d5261)
theorem checked1141 : source1141.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1142 : OrdinarySource := .rule 9 0 (.cond ⟨#[121,5,3], #[121,3], 313, 0, #[[0],[2]], []⟩ d5375 d10092)
theorem checked1142 : source1142.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1143 : OrdinarySource := .rule 15 0 (.cond ⟨#[24576,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[4097,2049,1025,513,257,129,65,33,17,9,5,3], 8193, 0, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12]], []⟩ d10093 d10094)
theorem checked1143 : source1143.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1144 : OrdinarySource := .rule 8 0 (.cond ⟨#[253,2], #[255], 1, 0, #[[0,1]], []⟩ d10099 d4929)
theorem checked1144 : source1144.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
