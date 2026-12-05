import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source90 : KLSource := .elementary (.bridge ⟨#[62], #[62], #[62], 7, 7, #[[0]], #[[0]], []⟩ d931 d932 d935 d935)
theorem checked90 : source90.check meanings = true := by decide +kernel

def source91 : KLSource := .elementary (.bridge ⟨#[63], #[63], #[], 1, 1, #[[0]], #[], []⟩ d936 d937 d940 d943)
theorem checked91 : source91.check meanings = true := by decide +kernel

def source92 : KLSource := .elementary (.bridge ⟨#[65535], #[65535], #[], 1, 1, #[[0]], #[], []⟩ d944 d1 d4 d947)
theorem checked92 : source92.check meanings = true := by decide +kernel

def source93 : KLSource := .elementary (.bridge ⟨#[65664,32896,16512,8320,4224,2176,1152,640,384,3], #[65664,32896,16512,8320,4224,2176,1152,640,384,3], #[65664,32896,16512,8320,4224,2176,1152,640,384], 129, 129, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8]], []⟩ d948 d949 d952 d956)
theorem checked93 : source93.check meanings = true := by decide +kernel

def source94 : KLSource := .elementary (.bridge ⟨#[7], #[7], #[], 1, 1, #[[0]], #[], []⟩ d957 d958 d961 d965)
theorem checked94 : source94.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
