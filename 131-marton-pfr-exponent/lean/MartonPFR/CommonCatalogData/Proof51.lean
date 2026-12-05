import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source255 : OrdinarySource := .rule 31 715827882 (.bridge ⟨#[1426063445,5570645,20736,1109], #[1426063445,5570645,21845], #[], 85, 1024, #[[0],[1],[2,3]], #[], [3]⟩ d2980 d2981 d2990 d2997)
theorem checked255 : source255.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source256 : OrdinarySource := .rule 31 715827882 (.bridge ⟨#[1431633921,21844], #[1431655765], #[], 21845, 1, #[[0,1]], #[], [1]⟩ d2998 d56 d3002 d3008)
theorem checked256 : source256.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source257 : OrdinarySource := .rule 15 10922 (.bridge ⟨#[21761,84], #[21845], #[], 85, 1, #[[0,1]], #[], [1]⟩ d3009 d56 d3014 d3020)
theorem checked257 : source257.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source258 : OrdinarySource := .rule 5 10 (.bridge ⟨#[23], #[23], #[], 1, 1, #[[0]], #[], []⟩ d3021 d56 d3025 d3025)
theorem checked258 : source258.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source259 : OrdinarySource := .rule 5 10 (.bridge ⟨#[23], #[23], #[], 2, 2, #[[0]], #[], []⟩ d3026 d831 d3029 d3029)
theorem checked259 : source259.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
