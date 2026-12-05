import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source35 : KLSource := .elementary (.coarsen ⟨#[4027514895,252641295,16711680,65280,255], #[4278190080,16711680,65280,255], 3855, 0, #[[0,1],[2],[3],[4]], []⟩ d364 d378)
theorem checked35 : source35.check meanings = true := by decide +kernel

def source36 : KLSource := .elementary (.coarsen ⟨#[4097,2049,1025,513,257,33,17,9,5,3], #[4097,2049,1025,513,257,33,17,5,3], 193, 9, #[[0],[1],[2],[3],[4],[5],[6],[8],[9]], [7]⟩ d379 d387)
theorem checked36 : source36.check meanings = true := by decide +kernel

def source37 : KLSource := .elementary (.coarsen ⟨#[512,256,128,64,44,28], #[540,284,156,92,48], 19, 0, #[[0,5],[1,5],[2,5],[3,5],[4,5]], []⟩ d404 d405)
theorem checked37 : source37.check meanings = true := by decide +kernel

def source38 : KLSource := .elementary (.coarsen ⟨#[65520,15], #[65535], 65280, 0, #[[0,1]], []⟩ d416 d422)
theorem checked38 : source38.check meanings = true := by decide +kernel

def source39 : KLSource := .elementary (.coarsen ⟨#[66,34,18,10,6], #[34,18,10,6], 1, 96, #[[1],[2],[3],[4]], [0, 1]⟩ d423 d429)
theorem checked39 : source39.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
