import MartonPFR.KLSemantics.Klstep9.Data

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry49 : CheckedKLRow := ⟨49, 1, (.bridge ⟨#[32768,32767], #[65535], #[32767], 7, 7, #[[0,1]], #[[1]], []⟩ d123 d501 d505 d509)⟩
theorem checked49 : entry49.valid table rows columns.size = true := by decide +kernel

def entry50 : CheckedKLRow := ⟨50, 1, (.bridge ⟨#[71,39,24], #[71,39,24], #[39,24], 12, 12, #[[0],[1],[2]], #[[1],[2]], []⟩ d510 d511 d516 d520)⟩
theorem checked50 : entry50.valid table rows columns.size = true := by decide +kernel

def entry51 : CheckedKLRow := ⟨51, 1, (.bridge ⟨#[8192,8137,48,5,3], #[8137,48,5,3], #[16329,48,5,3], 24, 24, #[[1],[2],[3],[4]], #[[0,1],[2],[3],[4]], []⟩ d521 d522 d527 d534)⟩
theorem checked51 : entry51.valid table rows columns.size = true := by decide +kernel

def entry52 : CheckedKLRow := ⟨52, 1, (.bridge ⟨#[8192,8191], #[8191], #[16383], 7, 7, #[[1]], #[[0,1]], []⟩ d535 d536 d541 d547)⟩
theorem checked52 : entry52.valid table rows columns.size = true := by decide +kernel

def entry53 : CheckedKLRow := ⟨53, 1, (.bridge ⟨#[16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], 5, 5, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12]], []⟩ d548 d549 d554 d554)⟩
theorem checked53 : entry53.valid table rows columns.size = true := by decide +kernel

def entry54 : CheckedKLRow := ⟨54, 1, (.bridge ⟨#[1024,897,66,34,18,10,6], #[897,66,34,18,10,6], #[1921,66,34,18,10,6], 3, 3, #[[1],[2],[3],[4],[5],[6]], #[[0,1],[2],[3],[4],[5],[6]], []⟩ d555 d556 d561 d567)⟩
theorem checked54 : entry54.valid table rows columns.size = true := by decide +kernel

def entry55 : CheckedKLRow := ⟨55, 1, (.bridge ⟨#[1024,969,48,5,3], #[969,48,5,3], #[1993,48,5,3], 24, 24, #[[1],[2],[3],[4]], #[[0,1],[2],[3],[4]], []⟩ d568 d569 d574 d580)⟩
theorem checked55 : entry55.valid table rows columns.size = true := by decide +kernel

def entry56 : CheckedKLRow := ⟨56, 1, (.shannon ⟨#[524295,262151,131079,65543,32775,16391,8199,4103,2055,1028,516,260,132,68,36,20,12], #[524288,262144,131072,65536,32768,16384,8192,4096,2048,515,259,131,67,35,19,11,7], #[524295,262151,131079,65543,32775,16391,8199,4103,2055,516,260,132,68,36,20,12], #[524288,262144,131072,65536,32768,16384,8192,4096,2048,1027,515,259,131,67,35,19,11,7], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[10],[11],[12],[13],[14],[15],[16]], #[[0,16],[1,16],[2,16],[3,16],[4,16],[5,16],[6,16],[7,16],[8,16],[9,16],[10,16],[11,16],[12,16],[13,16],[14,16],[15,16]], #[[],[0,1],[0,2],[0,3],[0,4],[0,5],[0,6],[0,7],[0,8],[0,9],[0,10],[0,11],[0,12],[0,13],[0,14],[0,15],[0,16],[0]], #[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]]⟩ d581 d600 d601 d606)⟩
theorem checked56 : entry56.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
