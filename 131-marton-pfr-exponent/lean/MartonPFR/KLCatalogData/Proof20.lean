import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source100 : KLSource := .elementary (.bridge ⟨#[9,5,3], #[9,5,3], #[9,5,3], 3073, 3073, #[[0],[1],[2]], #[[0],[1],[2]], []⟩ d1058 d1059 d1062 d1062)
theorem checked100 : source100.check meanings = true := by decide +kernel

def source101 : KLSource := .elementary (.bridge ⟨#[96,25,5,3], #[96,25,5,3], #[25,5,3], 33, 33, #[[0],[1],[2],[3]], #[[1],[2],[3]], []⟩ d1063 d1064 d1067 d1071)
theorem checked101 : source101.check meanings = true := by decide +kernel

def source102 : KLSource := .elementary (.bridge ⟨#[96,27,6], #[96,27,6], #[96,6], 33, 33, #[[0],[1],[2]], #[[0],[2]], []⟩ d1072 d1073 d1078 d1082)
theorem checked102 : source102.check meanings = true := by decide +kernel

def source103 : KLSource := .elementary (.positive d1083)
theorem checked103 : source103.check meanings = true := by decide +kernel

def source104 : KLSource := .elementary (.positive d1084)
theorem checked104 : source104.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
