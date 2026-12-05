import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source230 : KLSource := .cyclic ⟨1, 1, 1, d3151, d3155, d3163, d3170, d3173, #[[31],[0,1,31],[0,2,31],[0,3,31],[0,4,31],[0,5,31],[0,6,31],[0,7,31],[0,8,31],[0,9,31],[0,10,31],[0,11,31],[0,12,31],[0,13,31],[0,14,31],[0,15,31],[0,16,31],[0,17,31],[0,18,31],[0,19,31],[0,20,31],[0,21,31],[0,22,31],[0,23,31],[0,24,31],[0,25,31],[0,26,31],[0,27,31],[0,28,31],[0,29,31],[0,30,31],[0,31]], #[[0,31],[1,31],[2,31],[3,31],[4,31],[5,31],[6,31],[7,31],[8,31],[9,31],[10,31],[11,31],[12,31],[13,31],[14,31],[15,31],[16,31],[17,31],[18,31],[19,31],[20,31],[21,31],[22,31],[23,31],[24,31],[25,31],[26,31],[27,31],[28,31],[29,31],[30,31],[0]]⟩
theorem checked230 : source230.check meanings = true := by decide +kernel

def source231 : KLSource := .cyclic ⟨1, 1, 1, d3177, d3181, d3183, d3185, d468, #[[7],[0,1,7],[0,2,7],[3],[0,4,7],[0,5,7],[0,7],[6]], #[[0,6],[1,6],[2,6],[3],[4,6],[5,6],[7],[0]]⟩
theorem checked231 : source231.check meanings = true := by decide +kernel

def source232 : KLSource := .cyclic ⟨1, 1, 1, d3190, d3194, d3197, d3199, d3200, #[[3],[0,3],[1],[2]], #[[0,1],[2],[3],[0]]⟩
theorem checked232 : source232.check meanings = true := by decide +kernel

def source233 : KLSource := .cyclic ⟨1, 1, 1, d3205, d3209, d3213, d3215, d484, #[[1],[0,1]], #[[0,1],[0]]⟩
theorem checked233 : source233.check meanings = true := by decide +kernel

def source234 : KLSource := .elementary (.bridge ⟨#[3072,1017,3], #[1017,3], #[4089,3], 5, 5, #[[1],[2]], #[[0,1],[2]], []⟩ d3216 d3217 d3220 d3225)
theorem checked234 : source234.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
