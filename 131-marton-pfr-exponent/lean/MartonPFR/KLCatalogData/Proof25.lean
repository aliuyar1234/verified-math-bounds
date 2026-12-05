import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source125 : KLSource := .elementary (.bridge ⟨#[3072,1023], #[3072,1023], #[4095], 255, 3327, #[[0],[1]], #[[0,1]], [0]⟩ d293 d1502 d1499 d1503)
theorem checked125 : source125.check meanings = true := by decide +kernel

def source126 : KLSource := .elementary (.bridge ⟨#[3072,769,129,65,33,17,9,5,3], #[3072,769,129,65,33,17,9,5,3], #[769,129,65,33,17,9,5,3], 1025, 1025, #[[0],[1],[2],[3],[4],[5],[6],[7],[8]], #[[1],[2],[3],[4],[5],[6],[7],[8]], []⟩ d1504 d1505 d1508 d1511)
theorem checked126 : source126.check meanings = true := by decide +kernel

def source127 : KLSource := .elementary (.bridge ⟨#[32768,16384,8192,4096,2048,1024,512,256,128,64,32,31], #[32768,16384,8192,4096,2048,1024,512,256,128,64,32,31], #[65535], 1, 1, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]], #[[0,1,2,3,4,5,6,7,8,9,10,11]], []⟩ d1536 d944 d947 d1533)
theorem checked127 : source127.check meanings = true := by decide +kernel

def source128 : KLSource := .elementary (.bridge ⟨#[32769,16385,8193,4097,2049,1025,513,384,65,33,17,9,5,3], #[32769,16385,8193,4097,2049,1025,513,384,65,33,17,9,5,3], #[32769,16385,8193,4097,2049,1025,513,65,33,17,9,5,3], 129, 129, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13]], #[[0],[1],[2],[3],[4],[5],[6],[8],[9],[10],[11],[12],[13]], []⟩ d1537 d1538 d1540 d1541)
theorem checked128 : source128.check meanings = true := by decide +kernel

def source129 : KLSource := .elementary (.bridge ⟨#[4000,96,15], #[4000,96,15], #[4015,96], 63, 48, #[[0],[1],[2]], #[[0,2],[1]], [2]⟩ d340 d341 d1544 d1545)
theorem checked129 : source129.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
