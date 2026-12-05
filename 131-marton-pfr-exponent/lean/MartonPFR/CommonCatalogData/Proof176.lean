import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source880 : OrdinarySource := .rule 16 0 (.revcond ⟨#[65281], #[], 254, 65281, #[], [0]⟩ d8206 d0 d8205 d4)
theorem checked880 : source880.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source881 : OrdinarySource := .rule 16 0 (.revcond ⟨#[65281], #[], 255, 65281, #[], [0]⟩ d8131 d8207 d8133 d8208)
theorem checked881 : source881.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source882 : OrdinarySource := .rule 7 0 (.revcond ⟨#[66,34,18,10,6], #[96,18,10,6], 3, 0, #[[0,1],[2],[3],[4]], []⟩ d1803 d8215 d1802 d8212)
theorem checked882 : source882.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source883 : OrdinarySource := .rule 21 0 (.revcond ⟨#[81920,49152,1280,768,231,20,12], #[81920,49152,1280,768,20,12], 1997059, 0, #[[0],[1],[2],[3],[5],[6]], []⟩ d8118 d8225 d8125 d8221)
theorem checked883 : source883.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source884 : OrdinarySource := .rule 5 0 (.revcond ⟨#[9,4,3], #[13,3], 17, 0, #[[0,1],[2]], []⟩ d8233 d8234 d8230 d8237)
theorem checked884 : source884.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
