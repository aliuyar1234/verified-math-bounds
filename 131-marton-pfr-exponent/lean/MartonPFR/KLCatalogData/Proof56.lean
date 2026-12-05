import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source280 : KLSource := .elementary (.bridge ⟨#[64,57,6], #[57,6], #[121,6], 3, 3, #[[1],[2]], #[[0,1],[2]], []⟩ d3652 d3653 d3657 d3664)
theorem checked280 : source280.check meanings = true := by decide +kernel

def source281 : KLSource := .elementary (.bridge ⟨#[192,63], #[63], #[255], 1, 1, #[[1]], #[[0,1]], []⟩ d3665 d3666 d3669 d3673)
theorem checked281 : source281.check meanings = true := by decide +kernel

def source282 : KLSource := .elementary (.bridge ⟨#[196608,65481,48,5,3], #[65481,48,5,3], #[262089,48,5,3], 24, 24, #[[1],[2],[3],[4]], #[[0,1],[2],[3],[4]], []⟩ d3674 d3675 d3680 d3687)
theorem checked282 : source282.check meanings = true := by decide +kernel

def source283 : KLSource := .elementary (.bridge ⟨#[32768,32767], #[65535], #[32767], 7, 7, #[[0,1]], #[[1]], []⟩ d3343 d3688 d3692 d3695)
theorem checked283 : source283.check meanings = true := by decide +kernel

def source284 : KLSource := .elementary (.bridge ⟨#[71,39,24], #[71,39,24], #[39,24], 12, 12, #[[0],[1],[2]], #[[1],[2]], []⟩ d3696 d3697 d3701 d3705)
theorem checked284 : source284.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
