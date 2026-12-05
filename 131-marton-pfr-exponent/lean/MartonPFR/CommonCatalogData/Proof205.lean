import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1025 : OrdinarySource := .rule 13 0 (.revcond ⟨#[4098,2050,1026,514,258,130,66,34,18,10,6], #[4104,2056,1032,520,264,136,72,40,24,6], 3, 4098, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9],[10]], [0]⟩ d7350 d9309 d7349 d9306)
theorem checked1025 : source1025.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1026 : OrdinarySource := .rule 16 0 (.bridge ⟨#[64543], #[], #[], 65535, 992, #[], #[], [0]⟩ d0 d9310 d4 d9314)
theorem checked1026 : source1026.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1027 : OrdinarySource := .rule 10 0 (.revcond ⟨#[1020], #[], 3, 1020, #[], [0]⟩ d9317 d6882 d9316 d6883)
theorem checked1027 : source1027.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1028 : OrdinarySource := .rule 11 0 (.revcond ⟨#[1], #[], 2047, 0, #[], []⟩ d9321 d6770 d9318 d6771)
theorem checked1028 : source1028.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1029 : OrdinarySource := .rule 11 0 (.revcond ⟨#[1026,514,258,130,66,34,18,10,6], #[1056], 3, 1026, #[[0,5]], [0]⟩ d22 d9327 d28 d9324)
theorem checked1029 : source1029.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
