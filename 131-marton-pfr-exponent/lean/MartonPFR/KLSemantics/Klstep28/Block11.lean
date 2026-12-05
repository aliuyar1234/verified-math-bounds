import MartonPFR.KLSemantics.Klstep28.Data

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry89 : CheckedKLRow := ⟨89, 1, (.coarsen ⟨#[4027514895,252641295,16711680,65280,255], #[4278190080,16711680,65280,255], 3855, 0, #[[0,1],[2],[3],[4]], []⟩ d930 d944)⟩
theorem checked89 : entry89.valid table rows columns.size = true := by decide +kernel

def entry90 : CheckedKLRow := ⟨90, 1, (.coarsen ⟨#[4290772992,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1], #[4294901760,65535], 16711935, 0, #[[0,1,2,3,4,5,6],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]], []⟩ d1000 d1001)⟩
theorem checked90 : entry90.valid table rows columns.size = true := by decide +kernel

def entry91 : CheckedKLRow := ⟨91, 1, (.coarsen ⟨#[512,256,128,64,44,28], #[540,284,156,92,48], 19, 0, #[[0,5],[1,5],[2,5],[3,5],[4,5]], []⟩ d1017 d1018)⟩
theorem checked91 : entry91.valid table rows columns.size = true := by decide +kernel

def entry92 : CheckedKLRow := ⟨92, 1, (.coarsen ⟨#[60,2,1], #[61,3], 9, 0, #[[0,2],[1,2]], []⟩ d1031 d1032)⟩
theorem checked92 : entry92.valid table rows columns.size = true := by decide +kernel

def entry93 : CheckedKLRow := ⟨93, 1, (.coarsen ⟨#[65520,15], #[65535], 65280, 0, #[[0,1]], []⟩ d1043 d1048)⟩
theorem checked93 : entry93.valid table rows columns.size = true := by decide +kernel

def entry94 : CheckedKLRow := ⟨94, 1, (.coarsen ⟨#[66,34,18,10,6], #[34,18,10,6], 1, 96, #[[1],[2],[3],[4]], [0, 1]⟩ d1049 d1055)⟩
theorem checked94 : entry94.valid table rows columns.size = true := by decide +kernel

def entry95 : CheckedKLRow := ⟨95, 1, (.coarsen ⟨#[8193,4097,2049,1025,513,385,97,17,9,5,3], #[8193,4097,2049,1025,513,97,17,9,5,3], 64, 0, #[[0],[1],[2],[3],[4],[6],[7],[8],[9],[10]], []⟩ d1063 d1070)⟩
theorem checked95 : entry95.valid table rows columns.size = true := by decide +kernel

def entry96 : CheckedKLRow := ⟨96, 1, (.coarsen ⟨#[833,53,3], #[53,3], 12, 0, #[[1],[2]], []⟩ d1071 d1072)⟩
theorem checked96 : entry96.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
