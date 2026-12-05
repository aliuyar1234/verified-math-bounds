import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source105 : KLSource := .elementary (.positive d1085)
theorem checked105 : source105.check meanings = true := by decide +kernel

def source106 : KLSource := .elementary (.bridge ⟨#[46,30], #[46,30], #[], 2, 2, #[[0],[1]], #[], []⟩ d1086 d1087 d1089 d1092)
theorem checked106 : source106.check meanings = true := by decide +kernel

def source107 : KLSource := .elementary (.bridge ⟨#[57,7], #[57,7], #[], 1, 1, #[[0],[1]], #[], []⟩ d1093 d937 d940 d1098)
theorem checked107 : source107.check meanings = true := by decide +kernel

def source108 : KLSource := .elementary (.bridge ⟨#[8191], #[8191], #[], 1, 1, #[[0]], #[], []⟩ d1099 d1100 d1101 d1102)
theorem checked108 : source108.check meanings = true := by decide +kernel

def source109 : KLSource := .elementary (.bridge ⟨#[95,63], #[95,63], #[], 1, 1, #[[0],[1]], #[], []⟩ d1103 d1104 d1107 d1111)
theorem checked109 : source109.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
