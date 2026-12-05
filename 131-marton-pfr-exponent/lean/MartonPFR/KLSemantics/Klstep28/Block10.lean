import MartonPFR.KLSemantics.Klstep28.Data

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry81 : CheckedKLRow := ⟨81, 1, (.coarsen ⟨#[1027,515,387,35,19,11,7], #[1027,515,387,19,11,7], 96, 35, #[[0],[1],[2],[4],[5],[6]], [3]⟩ d847 d848)⟩
theorem checked81 : entry81.valid table rows columns.size = true := by decide +kernel

def entry82 : CheckedKLRow := ⟨82, 1, (.coarsen ⟨#[10485760,6291456,655360,393216,61455,3855,255], #[10485760,6291456,655360,393216,65280,255], 196623, 0, #[[0],[1],[2],[3],[4,5],[6]], []⟩ d859 d872)⟩
theorem checked82 : entry82.valid table rows columns.size = true := by decide +kernel

def entry83 : CheckedKLRow := ⟨83, 1, (.coarsen ⟨#[1536,385,17,9,5,3], #[1536,17,9,5,3], 97, 385, #[[0],[2],[3],[4],[5]], [1]⟩ d881 d891)⟩
theorem checked83 : entry83.valid table rows columns.size = true := by decide +kernel

def entry84 : CheckedKLRow := ⟨84, 1, (.coarsen ⟨#[1572864,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[1572864,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 524289, 0, #[[0],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], []⟩ d892 d893)⟩
theorem checked84 : entry84.valid table rows columns.size = true := by decide +kernel

def entry85 : CheckedKLRow := ⟨85, 1, (.coarsen ⟨#[3072,1023], #[4095], 1535, 0, #[[0,1]], []⟩ d894 d895)⟩
theorem checked85 : entry85.valid table rows columns.size = true := by decide +kernel

def entry86 : CheckedKLRow := ⟨86, 1, (.coarsen ⟨#[3072,1023], #[4095], 255, 0, #[[0,1]], []⟩ d905 d906)⟩
theorem checked86 : entry86.valid table rows columns.size = true := by decide +kernel

def entry87 : CheckedKLRow := ⟨87, 1, (.coarsen ⟨#[32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,14],[1,14],[2,14],[3,14],[4,14],[5,14],[6,14],[7,14],[8,14],[9,14],[10,14],[11,14],[12,14],[13,14]], [14]⟩ d907 d908)⟩
theorem checked87 : entry87.valid table rows columns.size = true := by decide +kernel

def entry88 : CheckedKLRow := ⟨88, 1, (.coarsen ⟨#[4027514880,252641280,16711680,65280,240,15], #[4027514895,252641295,16711680,65280,255], 3840, 252641280, #[[0,5],[1,5],[2],[3],[4,5]], [1]⟩ d924 d931)⟩
theorem checked88 : entry88.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
