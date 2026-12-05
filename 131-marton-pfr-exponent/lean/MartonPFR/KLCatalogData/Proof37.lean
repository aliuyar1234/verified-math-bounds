import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source185 : KLSource := .inverse ⟨1, 1, 1, 0, d2082, d2082, d2081, d2081, d2081⟩
theorem checked185 : source185.check meanings = true := by decide +kernel

def source186 : KLSource := .inverse ⟨1, 1, 1, 0, d2191, d2191, d2179, d2179, d2179⟩
theorem checked186 : source186.check meanings = true := by decide +kernel

def source187 : KLSource := .inverse ⟨1, 1, 1, 0, d2209, d2209, d2203, d2203, d2203⟩
theorem checked187 : source187.check meanings = true := by decide +kernel

def source188 : KLSource := .inverse ⟨1, 1, 1, 0, d2223, d2223, d2222, d2222, d2222⟩
theorem checked188 : source188.check meanings = true := by decide +kernel

def source189 : KLSource := .cyclic ⟨1, 1, 1, d2228, d2232, d2233, d1395, d1391, #[[2],[0,2],[1]], #[[0,1],[2],[0]]⟩
theorem checked189 : source189.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
