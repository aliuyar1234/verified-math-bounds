import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source315 : KLSource := .elementary (.bridge ⟨#[4089,3], #[4089,3], #[4089,3], 5, 5, #[[0],[1]], #[[0],[1]], []⟩ d3217 d3949 d3220 d3220)
theorem checked315 : source315.check meanings = true := by decide +kernel

def source316 : KLSource := .elementary (.bridge ⟨#[440,71], #[440,71], #[71], 135, 192, #[[0],[1]], #[[1]], [1]⟩ d3950 d3951 d3954 d3958)
theorem checked316 : source316.check meanings = true := by decide +kernel

def source317 : KLSource := .elementary (.bridge ⟨#[8185,6], #[8185,6], #[6], 3, 3, #[[0],[1]], #[[1]], []⟩ d3553 d3959 d3961 d3558)
theorem checked317 : source317.check meanings = true := by decide +kernel

def source318 : KLSource := .elementary (.positive d3962)
theorem checked318 : source318.check meanings = true := by decide +kernel

def source319 : KLSource := .elementary (.positive d3963)
theorem checked319 : source319.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
