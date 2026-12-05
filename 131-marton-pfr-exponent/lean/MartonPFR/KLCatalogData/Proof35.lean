import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source175 : KLSource := .inverse ⟨1, 1, 1, 0, d1935, d1935, d1930, d1930, d1930⟩
theorem checked175 : source175.check meanings = true := by decide +kernel

def source176 : KLSource := .inverse ⟨1, 1, 1, 0, d1961, d1961, d1952, d1952, d1952⟩
theorem checked176 : source176.check meanings = true := by decide +kernel

def source177 : KLSource := .inverse ⟨1, 1, 1, 0, d1975, d1975, d1971, d1971, d1971⟩
theorem checked177 : source177.check meanings = true := by decide +kernel

def source178 : KLSource := .inverse ⟨1, 1, 1, 0, d1989, d1989, d1985, d1985, d1985⟩
theorem checked178 : source178.check meanings = true := by decide +kernel

def source179 : KLSource := .inverse ⟨1, 1, 1, 0, d2013, d2013, d2005, d2005, d2005⟩
theorem checked179 : source179.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
