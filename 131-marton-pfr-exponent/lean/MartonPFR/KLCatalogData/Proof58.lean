import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source290 : KLSource := .elementary (.bridge ⟨#[8192,8189,3], #[8189,3], #[16381,3], 1, 1, #[[1],[2]], #[[0,1],[2]], []⟩ d3745 d3332 d3746 d3747)
theorem checked290 : source290.check meanings = true := by decide +kernel

def source291 : KLSource := .elementary (.bridge ⟨#[8192,8191], #[8191], #[16383], 7, 7, #[[1]], #[[0,1]], []⟩ d3748 d3749 d3754 d3760)
theorem checked291 : source291.check meanings = true := by decide +kernel

def source292 : KLSource := .elementary (.bridge ⟨#[1024,897,66,34,18,10,6], #[897,66,34,18,10,6], #[1921,66,34,18,10,6], 3, 3, #[[1],[2],[3],[4],[5],[6]], #[[0,1],[2],[3],[4],[5],[6]], []⟩ d3761 d3762 d3767 d3773)
theorem checked292 : source292.check meanings = true := by decide +kernel

def source293 : KLSource := .elementary (.bridge ⟨#[1024,969,48,5,3], #[969,48,5,3], #[1993,48,5,3], 24, 24, #[[1],[2],[3],[4]], #[[0,1],[2],[3],[4]], []⟩ d3774 d3775 d3780 d3786)
theorem checked293 : source293.check meanings = true := by decide +kernel

def source294 : KLSource := .elementary (.coarsen ⟨#[1025,513,97,17,9,5,3], #[1025,513,17,9,5,3], 385, 0, #[[0],[1],[3],[4],[5],[6]], []⟩ d263 d3787)
theorem checked294 : source294.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
