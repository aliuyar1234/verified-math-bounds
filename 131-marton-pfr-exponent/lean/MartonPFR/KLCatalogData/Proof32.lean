import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source160 : KLSource := .inverse ⟨1, 1, 1, 0, d1712, d1712, d1711, d1711, d1711⟩
theorem checked160 : source160.check meanings = true := by decide +kernel

def source161 : KLSource := .inverse ⟨1, 1, 1, 0, d1723, d1723, d1720, d1720, d1720⟩
theorem checked161 : source161.check meanings = true := by decide +kernel

def source162 : KLSource := .inverse ⟨1, 1, 1, 0, d1737, d1737, d1733, d1733, d1733⟩
theorem checked162 : source162.check meanings = true := by decide +kernel

def source163 : KLSource := .inverse ⟨1, 1, 1, 0, d1750, d1750, d1747, d1747, d1747⟩
theorem checked163 : source163.check meanings = true := by decide +kernel

def source164 : KLSource := .inverse ⟨1, 1, 1, 0, d1767, d1767, d1760, d1760, d1760⟩
theorem checked164 : source164.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
