import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source40 : KLSource := .elementary (.coarsen ⟨#[786433,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[788480,133120,67584,34816,18432,10240,6144,1025,513,257,129,65,33,17,9,5,3], 1048577, 0, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17]], []⟩ d430 d439)
theorem checked40 : source40.check meanings = true := by decide +kernel

def source41 : KLSource := .elementary (.coarsen ⟨#[833,53,3], #[53,3], 12, 0, #[[1],[2]], []⟩ d440 d441)
theorem checked41 : source41.check meanings = true := by decide +kernel

def source42 : KLSource := .elementary (.coarsen ⟨#[8388608,4194304,2097152,1110016,1044480,2048,1024,512,271,255], #[9498624,5304320,3207168,1044480,2319,1295,783,255], 61455, 0, #[[0,3],[1,3],[2,3],[4],[5,8],[6,8],[7,8],[9]], []⟩ d467 d468)
theorem checked42 : source42.check meanings = true := by decide +kernel

def source43 : KLSource := .elementary (.coarsen ⟨#[960,32,23,8], #[992,31], 103, 0, #[[0,1],[2,3]], []⟩ d483 d484)
theorem checked43 : source43.check meanings = true := by decide +kernel

def source44 : KLSource := .elementary (.coarsen ⟨#[8,4,2], #[10,6], 1, 2, #[[0,2],[1,2]], [2]⟩ d485 d486)
theorem checked44 : source44.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
