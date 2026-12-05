import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source85 : KLSource := .elementary (.bridge ⟨#[3776,448,49,15], #[3776,448,49,15], #[3776,448,62], 193, 193, #[[0],[1],[2],[3]], #[[0],[1],[2,3]], []⟩ d893 d894 d900 d904)
theorem checked85 : source85.check meanings = true := by decide +kernel

def source86 : KLSource := .elementary (.bridge ⟨#[44,28], #[44,28], #[44,28], 13, 13, #[[0],[1]], #[[0],[1]], []⟩ d905 d906 d909 d909)
theorem checked86 : source86.check meanings = true := by decide +kernel

def source87 : KLSource := .elementary (.bridge ⟨#[44,28,3], #[44,28,3], #[44,28], 13, 13, #[[0],[1],[2]], #[[0],[1]], []⟩ d910 d906 d909 d913)
theorem checked87 : source87.check meanings = true := by decide +kernel

def source88 : KLSource := .elementary (.bridge ⟨#[520,385,97,17,5,3], #[520,385,97,17,5,3], #[385,97,17,5,3], 9, 9, #[[0],[1],[2],[3],[4],[5]], #[[1],[2],[3],[4],[5]], []⟩ d914 d915 d918 d922)
theorem checked88 : source88.check meanings = true := by decide +kernel

def source89 : KLSource := .elementary (.bridge ⟨#[60,3], #[60,3], #[3], 5, 5, #[[0],[1]], #[[1]], []⟩ d923 d924 d926 d930)
theorem checked89 : source89.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
