import MartonPFR.KLSemantics.Klstep9.Data

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry73 : CheckedKLRow := ⟨73, 1, (.coarsen ⟨#[262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[262146,131074,65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,17],[1,17],[2,17],[3,17],[4,17],[5,17],[6,17],[7,17],[8,17],[9,17],[10,17],[11,17],[12,17],[13,17],[14,17],[15,17],[16,17]], [17]⟩ d785 d786)⟩
theorem checked73 : entry73.valid table rows columns.size = true := by decide +kernel

def entry74 : CheckedKLRow := ⟨74, 1, (.coarsen ⟨#[3072,1023], #[4095], 1535, 0, #[[0,1]], []⟩ d787 d788)⟩
theorem checked74 : entry74.valid table rows columns.size = true := by decide +kernel

def entry75 : CheckedKLRow := ⟨75, 1, (.coarsen ⟨#[3072,1023], #[4095], 255, 0, #[[0,1]], []⟩ d798 d799)⟩
theorem checked75 : entry75.valid table rows columns.size = true := by decide +kernel

def entry76 : CheckedKLRow := ⟨76, 1, (.coarsen ⟨#[32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,14],[1,14],[2,14],[3,14],[4,14],[5,14],[6,14],[7,14],[8,14],[9,14],[10,14],[11,14],[12,14],[13,14]], [14]⟩ d800 d801)⟩
theorem checked76 : entry76.valid table rows columns.size = true := by decide +kernel

def entry77 : CheckedKLRow := ⟨77, 1, (.coarsen ⟨#[3855,128,64,32,31], #[3855,159,95,63], 15, 0, #[[0],[1,4],[2,4],[3,4]], []⟩ d818 d819)⟩
theorem checked77 : entry77.valid table rows columns.size = true := by decide +kernel

def entry78 : CheckedKLRow := ⟨78, 1, (.coarsen ⟨#[4027514880,252641280,16711680,65280,240,15], #[4027514895,252641295,16711680,65280,255], 3840, 252641280, #[[0,5],[1,5],[2],[3],[4,5]], [1]⟩ d835 d842)⟩
theorem checked78 : entry78.valid table rows columns.size = true := by decide +kernel

def entry79 : CheckedKLRow := ⟨79, 1, (.coarsen ⟨#[4027514895,252641295,16711680,65280,255], #[4278190080,16711680,65280,255], 3855, 0, #[[0,1],[2],[3],[4]], []⟩ d841 d855)⟩
theorem checked79 : entry79.valid table rows columns.size = true := by decide +kernel

def entry80 : CheckedKLRow := ⟨80, 1, (.coarsen ⟨#[4294901760,65280,255], #[4294901760,65535], 4278190080, 65280, #[[0],[1,2]], [1]⟩ d861 d868)⟩
theorem checked80 : entry80.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
