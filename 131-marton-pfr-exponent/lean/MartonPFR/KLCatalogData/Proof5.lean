import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source25 : KLSource := .elementary (.coarsen ⟨#[17179607040,196863,65535], #[17179607040,65535], 66846975, 0, #[[0],[2]], []⟩ d267 d268)
theorem checked25 : source25.check meanings = true := by decide +kernel

def source26 : KLSource := .elementary (.coarsen ⟨#[262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[262146,131074,65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,17],[1,17],[2,17],[3,17],[4,17],[5,17],[6,17],[7,17],[8,17],[9,17],[10,17],[11,17],[12,17],[13,17],[14,17],[15,17],[16,17]], [17]⟩ d269 d270)
theorem checked26 : source26.check meanings = true := by decide +kernel

def source27 : KLSource := .elementary (.coarsen ⟨#[262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[327680,196608,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 524289, 262145, #[[0,2],[1,2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17]], [0]⟩ d271 d280)
theorem checked27 : source27.check meanings = true := by decide +kernel

def source28 : KLSource := .elementary (.coarsen ⟨#[3072,1023], #[4095], 1535, 0, #[[0,1]], []⟩ d281 d282)
theorem checked28 : source28.check meanings = true := by decide +kernel

def source29 : KLSource := .elementary (.coarsen ⟨#[3072,1023], #[4095], 255, 0, #[[0,1]], []⟩ d293 d294)
theorem checked29 : source29.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
