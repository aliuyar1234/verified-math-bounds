import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source300 : KLSource := .elementary (.coarsen ⟨#[4290772992,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1], #[4294901760,65535], 16711935, 0, #[[0,1,2,3,4,5,6],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]], []⟩ d3861 d2732)
theorem checked300 : source300.check meanings = true := by decide +kernel

def source301 : KLSource := .elementary (.coarsen ⟨#[60,2,1], #[61,3], 9, 0, #[[0,2],[1,2]], []⟩ d3869 d3870)
theorem checked301 : source301.check meanings = true := by decide +kernel

def source302 : KLSource := .elementary (.coarsen ⟨#[8193,4097,2049,1025,513,385,97,17,9,5,3], #[8193,4097,2049,1025,513,97,17,9,5,3], 64, 0, #[[0],[1],[2],[3],[4],[6],[7],[8],[9],[10]], []⟩ d3877 d3883)
theorem checked302 : source302.check meanings = true := by decide +kernel

def source303 : KLSource := .elementary (.coarsen ⟨#[524303,262159,131087,61455,3855,255], #[655360,393216,61455,3855,255], 65536, 131087, #[[0,2],[1,2],[3],[4],[5]], [2]⟩ d3884 d3885)
theorem checked303 : source303.check meanings = true := by decide +kernel

def source304 : KLSource := .elementary (.bridge ⟨#[103,24], #[103,24], #[24], 40, 40, #[[0],[1]], #[[1]], []⟩ d3886 d3887 d3889 d3893)
theorem checked304 : source304.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
