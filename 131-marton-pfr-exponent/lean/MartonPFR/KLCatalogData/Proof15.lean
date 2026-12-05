import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source75 : KLSource := .elementary (.bridge ⟨#[192,57,3], #[192,57,3], #[192,57,3], 833, 833, #[[0],[1],[2]], #[[0],[1],[2]], []⟩ d802 d803 d808 d808)
theorem checked75 : source75.check meanings = true := by decide +kernel

def source76 : KLSource := .elementary (.bridge ⟨#[192,57,5,3], #[192,57,5,3], #[192,5,3], 89, 96, #[[0],[1],[2],[3]], #[[0],[2],[3]], [1]⟩ d809 d810 d815 d819)
theorem checked76 : source76.check meanings = true := by decide +kernel

def source77 : KLSource := .elementary (.bridge ⟨#[192,63], #[192,63], #[192], 95, 96, #[[0],[1]], #[[0]], [1]⟩ d820 d821 d822 d826)
theorem checked77 : source77.check meanings = true := by decide +kernel

def source78 : KLSource := .elementary (.bridge ⟨#[240,15], #[240,15], #[240], 23, 24, #[[0],[1]], #[[0]], [1]⟩ d827 d828 d831 d834)
theorem checked78 : source78.check meanings = true := by decide +kernel

def source79 : KLSource := .elementary (.bridge ⟨#[245823,15423,1020], #[245823,15423,1020], #[261120,1020], 1, 1, #[[0],[1],[2]], #[[0,1],[2]], []⟩ d835 d836 d843 d847)
theorem checked79 : source79.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
