import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source60 : KLSource := .elementary (.coarsen ⟨#[24,4,2,1], #[25,5,3], 32, 1, #[[0,3],[1,3],[2,3]], [3]⟩ d693 d694)
theorem checked60 : source60.check meanings = true := by decide +kernel

def source61 : KLSource := .elementary (.coarsen ⟨#[2,1], #[3], 4, 1, #[[0,1]], [1]⟩ d695 d696)
theorem checked61 : source61.check meanings = true := by decide +kernel

def source62 : KLSource := .elementary (.coarsen ⟨#[48,8,4,2,1], #[49,9,5,3], 64, 1, #[[0,4],[1,4],[2,4],[3,4]], [4]⟩ d697 d698)
theorem checked62 : source62.check meanings = true := by decide +kernel

def source63 : KLSource := .elementary (.coarsen ⟨#[32,16,4,2,1], #[33,17,5,3], 8, 1, #[[0,4],[1,4],[2,4],[3,4]], [4]⟩ d699 d700)
theorem checked63 : source63.check meanings = true := by decide +kernel

def source64 : KLSource := .elementary (.coarsen ⟨#[17179607040,196608,65280,255], #[17179607040,196863,65535], 66846720, 255, #[[0],[1,3],[2,3]], [3]⟩ d716 d267)
theorem checked64 : source64.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
