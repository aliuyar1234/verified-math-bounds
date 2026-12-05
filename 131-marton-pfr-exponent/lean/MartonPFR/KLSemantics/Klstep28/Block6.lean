import MartonPFR.KLSemantics.Klstep28.Data

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry49 : CheckedKLRow := ⟨49, 1, (.bridge ⟨#[524800,262656,131584,66048,33280,16896,8704,4608,2560,1536,255], #[524800,262656,131584,66048,33280,16896,8704,4608,2560,1536,255], #[262656,131584,66048,33280,16896,8704,4608,2560,1536,255], 783, 783, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], []⟩ d366 d365 d495 d371)⟩
theorem checked49 : entry49.valid table rows columns.size = true := by decide +kernel

def entry50 : CheckedKLRow := ⟨50, 1, (.bridge ⟨#[192,55,15], #[55,15], #[247,15], 7, 7, #[[1],[2]], #[[0,1],[2]], []⟩ d496 d497 d504 d511)⟩
theorem checked50 : entry50.valid table rows columns.size = true := by decide +kernel

def entry51 : CheckedKLRow := ⟨51, 1, (.bridge ⟨#[55340232221128654848,4,3], #[55340232221128654848,3], #[55340232221128654848,7], 18446744073709551617, 18446744073709551617, #[[0],[2]], #[[0],[1,2]], []⟩ d512 d513 d518 d525)⟩
theorem checked51 : entry51.valid table rows columns.size = true := by decide +kernel

def entry52 : CheckedKLRow := ⟨52, 1, (.bridge ⟨#[64,57,6], #[57,6], #[121,6], 3, 3, #[[1],[2]], #[[0,1],[2]], []⟩ d526 d527 d532 d539)⟩
theorem checked52 : entry52.valid table rows columns.size = true := by decide +kernel

def entry53 : CheckedKLRow := ⟨53, 1, (.bridge ⟨#[192,63], #[63], #[255], 1, 1, #[[1]], #[[0,1]], []⟩ d540 d541 d546 d552)⟩
theorem checked53 : entry53.valid table rows columns.size = true := by decide +kernel

def entry54 : CheckedKLRow := ⟨54, 1, (.bridge ⟨#[196608,65481,48,5,3], #[65481,48,5,3], #[262089,48,5,3], 24, 24, #[[1],[2],[3],[4]], #[[0,1],[2],[3],[4]], []⟩ d553 d554 d559 d566)⟩
theorem checked54 : entry54.valid table rows columns.size = true := by decide +kernel

def entry55 : CheckedKLRow := ⟨55, 1, (.bridge ⟨#[65281,254], #[65535], #[], 255, 1, #[[0,1]], #[], [1]⟩ d567 d568 d571 d578)⟩
theorem checked55 : entry55.valid table rows columns.size = true := by decide +kernel

def entry56 : CheckedKLRow := ⟨56, 1, (.bridge ⟨#[32768,32767], #[65535], #[32767], 7, 7, #[[0,1]], #[[1]], []⟩ d146 d579 d583 d587)⟩
theorem checked56 : entry56.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
