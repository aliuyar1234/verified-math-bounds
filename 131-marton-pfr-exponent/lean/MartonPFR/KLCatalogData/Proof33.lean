import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source165 : KLSource := .inverse ⟨1, 1, 1, 0, d1778, d1778, d1777, d1777, d1777⟩
theorem checked165 : source165.check meanings = true := by decide +kernel

def source166 : KLSource := .inverse ⟨1, 1, 1, 0, d1797, d1797, d1792, d1792, d1792⟩
theorem checked166 : source166.check meanings = true := by decide +kernel

def source167 : KLSource := .inverse ⟨1, 1, 1, 0, d1817, d1817, d1810, d1810, d1810⟩
theorem checked167 : source167.check meanings = true := by decide +kernel

def source168 : KLSource := .inverse ⟨1, 1, 1, 0, d1830, d1830, d1827, d1827, d1827⟩
theorem checked168 : source168.check meanings = true := by decide +kernel

def source169 : KLSource := .inverse ⟨1, 1, 1, 0, d1843, d1843, d1840, d1840, d1840⟩
theorem checked169 : source169.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
