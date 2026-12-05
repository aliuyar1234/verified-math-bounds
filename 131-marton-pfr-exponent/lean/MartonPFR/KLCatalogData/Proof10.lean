import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source50 : KLSource := .elementary (.coarsen ⟨#[256,128,64,32,16,8,4,2], #[258,130,66,34,18,10,6], 1, 2, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], [7]⟩ d497 d498)
theorem checked50 : source50.check meanings = true := by decide +kernel

def source51 : KLSource := .elementary (.coarsen ⟨#[32768,16384,8192,6144,1024,512,256,192], #[32960,16576,8384,6336,1216,704,448], 1, 192, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], [7]⟩ d499 d500)
theorem checked51 : source51.check meanings = true := by decide +kernel

def source52 : KLSource := .elementary (.coarsen ⟨#[512,256,128,64,32,16,8,4,2], #[514,258,130,66,34,18,10,6], 1, 2, #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8]], [8]⟩ d501 d502)
theorem checked52 : source52.check meanings = true := by decide +kernel

def source53 : KLSource := .elementary (.coarsen ⟨#[65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,15],[1,15],[2,15],[3,15],[4,15],[5,15],[6,15],[7,15],[8,15],[9,15],[10,15],[11,15],[12,15],[13,15],[14,15]], [15]⟩ d503 d504)
theorem checked53 : source53.check meanings = true := by decide +kernel

def source54 : KLSource := .elementary (.coarsen ⟨#[64,32,16,8,4,2], #[66,34,18,10,6], 1, 2, #[[0,5],[1,5],[2,5],[3,5],[4,5]], [5]⟩ d505 d506)
theorem checked54 : source54.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
