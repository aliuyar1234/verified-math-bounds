import MartonPFR.KLSemantics.Klstep9.Data

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry81 : CheckedKLRow := ⟨81, 1, (.coarsen ⟨#[512,256,128,64,44,28], #[540,284,156,92,48], 19, 0, #[[0,5],[1,5],[2,5],[3,5],[4,5]], []⟩ d884 d885)⟩
theorem checked81 : entry81.valid table rows columns.size = true := by decide +kernel

def entry82 : CheckedKLRow := ⟨82, 1, (.coarsen ⟨#[60,2,1], #[61,3], 9, 0, #[[0,2],[1,2]], []⟩ d898 d899)⟩
theorem checked82 : entry82.valid table rows columns.size = true := by decide +kernel

def entry83 : CheckedKLRow := ⟨83, 1, (.coarsen ⟨#[65520,15], #[65535], 65280, 0, #[[0,1]], []⟩ d910 d915)⟩
theorem checked83 : entry83.valid table rows columns.size = true := by decide +kernel

def entry84 : CheckedKLRow := ⟨84, 1, (.coarsen ⟨#[66,34,18,10,6], #[34,18,10,6], 1, 96, #[[1],[2],[3],[4]], [0, 1]⟩ d916 d922)⟩
theorem checked84 : entry84.valid table rows columns.size = true := by decide +kernel

def entry85 : CheckedKLRow := ⟨85, 1, (.coarsen ⟨#[8193,4097,2049,1025,513,385,97,17,9,5,3], #[8193,4097,2049,1025,513,97,17,9,5,3], 64, 0, #[[0],[1],[2],[3],[4],[6],[7],[8],[9],[10]], []⟩ d930 d937)⟩
theorem checked85 : entry85.valid table rows columns.size = true := by decide +kernel

def entry86 : CheckedKLRow := ⟨86, 1, (.coarsen ⟨#[833,53,3], #[53,3], 12, 0, #[[1],[2]], []⟩ d938 d939)⟩
theorem checked86 : entry86.valid table rows columns.size = true := by decide +kernel

def entry87 : CheckedKLRow := ⟨87, 1, (.coarsen ⟨#[8388608,4194304,2097152,1110016,1044480,2048,1024,512,271,255], #[9498624,5304320,3207168,1044480,2319,1295,783,255], 61455, 0, #[[0,3],[1,3],[2,3],[4],[5,8],[6,8],[7,8],[9]], []⟩ d965 d966)⟩
theorem checked87 : entry87.valid table rows columns.size = true := by decide +kernel

def entry88 : CheckedKLRow := ⟨88, 1, (.coarsen ⟨#[960,32,23,8], #[992,31], 103, 0, #[[0,1],[2,3]], []⟩ d981 d982)⟩
theorem checked88 : entry88.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
