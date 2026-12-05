import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source45 : KLSource := .elementary (.coarsen ⟨#[1024,512,256,128,64,32,16,8,4,2], #[1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]], [9]⟩ d487 d488)
theorem checked45 : source45.check meanings = true := by decide +kernel

def source46 : KLSource := .elementary (.coarsen ⟨#[128,64,32,16,8,4,2], #[130,66,34,18,10,6], 1, 2, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6]], [6]⟩ d489 d490)
theorem checked46 : source46.check meanings = true := by decide +kernel

def source47 : KLSource := .elementary (.coarsen ⟨#[16,8,4,2], #[18,10,6], 1, 2, #[[0,3],[1,3],[2,3]], [3]⟩ d491 d492)
theorem checked47 : source47.check meanings = true := by decide +kernel

def source48 : KLSource := .elementary (.coarsen ⟨#[2048,1024,512,256,128,64,32,16,8,6], #[2054,1030,518,262,134,70,38,22,14], 1, 6, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]], [9]⟩ d493 d494)
theorem checked48 : source48.check meanings = true := by decide +kernel

def source49 : KLSource := .elementary (.coarsen ⟨#[2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256], #[2097408,1048832,524544,262400,131328,65792,33024,16640,8448,4352,2304,1280,768], 1, 256, #[[0,13],[1,13],[2,13],[3,13],[4,13],[5,13],[6,13],[7,13],[8,13],[9,13],[10,13],[11,13],[12,13]], [13]⟩ d495 d496)
theorem checked49 : source49.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
