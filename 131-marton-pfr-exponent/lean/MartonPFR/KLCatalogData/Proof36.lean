import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source180 : KLSource := .inverse ⟨1, 1, 1, 0, d2023, d2023, d2022, d2022, d2022⟩
theorem checked180 : source180.check meanings = true := by decide +kernel

def source181 : KLSource := .inverse ⟨1, 1, 1, 0, d2034, d2034, d2033, d2033, d2033⟩
theorem checked181 : source181.check meanings = true := by decide +kernel

def source182 : KLSource := .inverse ⟨1, 1, 1, 0, d2041, d2041, d2040, d2040, d2040⟩
theorem checked182 : source182.check meanings = true := by decide +kernel

def source183 : KLSource := .inverse ⟨1, 1, 1, 0, d2052, d2052, d2051, d2051, d2051⟩
theorem checked183 : source183.check meanings = true := by decide +kernel

def source184 : KLSource := .inverse ⟨1, 1, 1, 0, d2067, d2067, d2062, d2062, d2062⟩
theorem checked184 : source184.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
