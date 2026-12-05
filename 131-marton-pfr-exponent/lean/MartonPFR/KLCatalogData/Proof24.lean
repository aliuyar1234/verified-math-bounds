import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source120 : KLSource := .elementary (.bridge ⟨#[1536,385,17,9,5,3], #[1536,385,17,9,5,3], #[1536,17,9,5,3], 97, 97, #[[0],[1],[2],[3],[4],[5]], #[[0],[2],[3],[4],[5]], []⟩ d1452 d1460 d1457 d1449)
theorem checked120 : source120.check meanings = true := by decide +kernel

def source121 : KLSource := .elementary (.bridge ⟨#[16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[16385,8193,4097,2049,1025,513,384,65,33,17,9,5,3], 32769, 32769, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13]], #[[0],[1],[2],[3],[4],[5],[6,7],[8],[9],[10],[11],[12],[13]], []⟩ d1461 d1470 d1467 d1473)
theorem checked121 : source121.check meanings = true := by decide +kernel

def source122 : KLSource := .elementary (.bridge ⟨#[192,53,12,3], #[192,53,12,3], #[192,53,3], 833, 833, #[[0],[1],[2],[3]], #[[0],[1],[3]], []⟩ d1085 d1474 d1478 d1482)
theorem checked122 : source122.check meanings = true := by decide +kernel

def source123 : KLSource := .elementary (.bridge ⟨#[2051,1027,515,387,96,19,11,7], #[2051,1027,515,387,96,19,11,7], #[2051,1027,515,387,19,11,7], 35, 35, #[[0],[1],[2],[3],[4],[5],[6],[7]], #[[0],[1],[2],[3],[5],[6],[7]], []⟩ d1483 d1484 d1487 d1491)
theorem checked123 : source123.check meanings = true := by decide +kernel

def source124 : KLSource := .elementary (.bridge ⟨#[3072,1023], #[3072,1023], #[3072], 1535, 1536, #[[0],[1]], #[[0]], [1]⟩ d281 d1492 d1494 d1496)
theorem checked124 : source124.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
