import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source170 : KLSource := .inverse ⟨1, 1, 1, 0, d1857, d1857, d1853, d1853, d1853⟩
theorem checked170 : source170.check meanings = true := by decide +kernel

def source171 : KLSource := .inverse ⟨1, 1, 1, 0, d1872, d1872, d1867, d1867, d1867⟩
theorem checked171 : source171.check meanings = true := by decide +kernel

def source172 : KLSource := .inverse ⟨1, 1, 1, 0, d1892, d1892, d1890, d1890, d1890⟩
theorem checked172 : source172.check meanings = true := by decide +kernel

def source173 : KLSource := .inverse ⟨1, 1, 1, 0, d1906, d1906, d1902, d1902, d1902⟩
theorem checked173 : source173.check meanings = true := by decide +kernel

def source174 : KLSource := .inverse ⟨1, 1, 1, 0, d1920, d1920, d1916, d1916, d1916⟩
theorem checked174 : source174.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
