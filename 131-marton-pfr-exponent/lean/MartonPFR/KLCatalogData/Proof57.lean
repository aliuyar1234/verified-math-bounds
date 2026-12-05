import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source285 : KLSource := .elementary (.bridge ⟨#[75539416981840613867520,2048,2047], #[75539416981840613867520,2047], #[75539416981840613867520,4095], 18446744073709551617, 18446744073709551617, #[[0],[2]], #[[0],[1,2]], []⟩ d3706 d3707 d3712 d3719)
theorem checked285 : source285.check meanings = true := by decide +kernel

def source286 : KLSource := .elementary (.bridge ⟨#[75539416981840613867520,2048,2047], #[75539416981840613867520,4095], #[75539416981840613867520,2047], 18446744073709551617, 18446744073709551617, #[[0],[1,2]], #[[0],[2]], []⟩ d3707 d3706 d3721 d3719)
theorem checked286 : source286.check meanings = true := by decide +kernel

def source287 : KLSource := .elementary (.bridge ⟨#[75539416981840613867520,4096,4095], #[75539416981840613867520,4095], #[75539416981840613867520,8191], 18446744073709551617, 18446744073709551617, #[[0],[2]], #[[0],[1,2]], []⟩ d3707 d3722 d3726 d3731)
theorem checked287 : source287.check meanings = true := by decide +kernel

def source288 : KLSource := .elementary (.bridge ⟨#[75539416981840613867520,4096,4095], #[75539416981840613867520,8191], #[75539416981840613867520,4095], 18446744073709551617, 18446744073709551617, #[[0],[1,2]], #[[0],[2]], []⟩ d3722 d3707 d3712 d3731)
theorem checked288 : source288.check meanings = true := by decide +kernel

def source289 : KLSource := .elementary (.bridge ⟨#[8192,8137,48,5,3], #[8137,48,5,3], #[16329,48,5,3], 24, 24, #[[1],[2],[3],[4]], #[[0,1],[2],[3],[4]], []⟩ d3732 d3733 d3738 d3744)
theorem checked289 : source289.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
