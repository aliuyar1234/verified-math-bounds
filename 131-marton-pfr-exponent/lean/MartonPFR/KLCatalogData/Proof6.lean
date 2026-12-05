import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source30 : KLSource := .elementary (.coarsen ⟨#[32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,14],[1,14],[2,14],[3,14],[4,14],[5,14],[6,14],[7,14],[8,14],[9,14],[10,14],[11,14],[12,14],[13,14]], [14]⟩ d295 d296)
theorem checked30 : source30.check meanings = true := by decide +kernel

def source31 : KLSource := .elementary (.coarsen ⟨#[3840,160,96,15], #[3855,160,96], 159, 0, #[[0,3],[1],[2]], []⟩ d308 d315)
theorem checked31 : source31.check meanings = true := by decide +kernel

def source32 : KLSource := .elementary (.coarsen ⟨#[3855,128,64,32,31], #[3855,159,95,63], 15, 0, #[[0],[1,4],[2,4],[3,4]], []⟩ d331 d332)
theorem checked32 : source32.check meanings = true := by decide +kernel

def source33 : KLSource := .elementary (.coarsen ⟨#[4000,96,15], #[4015,96], 63, 15, #[[0,2],[1]], [2]⟩ d340 d341)
theorem checked33 : source33.check meanings = true := by decide +kernel

def source34 : KLSource := .elementary (.coarsen ⟨#[4027514880,252641280,16711680,65280,240,15], #[4027514895,252641295,16711680,65280,255], 3840, 252641280, #[[0,5],[1,5],[2],[3],[4,5]], [1]⟩ d358 d365)
theorem checked34 : source34.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
