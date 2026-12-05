import MartonPFR.KLSemantics.Klstep28.Data

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry57 : CheckedKLRow := ⟨57, 1, (.bridge ⟨#[71,39,24], #[71,39,24], #[39,24], 12, 12, #[[0],[1],[2]], #[[1],[2]], []⟩ d588 d589 d594 d598)⟩
theorem checked57 : entry57.valid table rows columns.size = true := by decide +kernel

def entry58 : CheckedKLRow := ⟨58, 1, (.bridge ⟨#[75539416981840613867520,4096,4095], #[75539416981840613867520,4095], #[75539416981840613867520,8191], 18446744073709551617, 18446744073709551617, #[[0],[2]], #[[0],[1,2]], []⟩ d599 d600 d605 d612)⟩
theorem checked58 : entry58.valid table rows columns.size = true := by decide +kernel

def entry59 : CheckedKLRow := ⟨59, 1, (.bridge ⟨#[75539416981840613867520,4096,4095], #[75539416981840613867520,8191], #[75539416981840613867520,4095], 18446744073709551617, 18446744073709551617, #[[0],[1,2]], #[[0],[2]], []⟩ d600 d599 d614 d612)⟩
theorem checked59 : entry59.valid table rows columns.size = true := by decide +kernel

def entry60 : CheckedKLRow := ⟨60, 1, (.bridge ⟨#[8192,8137,48,5,3], #[8137,48,5,3], #[16329,48,5,3], 24, 24, #[[1],[2],[3],[4]], #[[0,1],[2],[3],[4]], []⟩ d615 d616 d621 d628)⟩
theorem checked60 : entry60.valid table rows columns.size = true := by decide +kernel

def entry61 : CheckedKLRow := ⟨61, 1, (.bridge ⟨#[8192,8189,3], #[8189,3], #[16381,3], 1, 1, #[[1],[2]], #[[0,1],[2]], []⟩ d629 d131 d633 d639)⟩
theorem checked61 : entry61.valid table rows columns.size = true := by decide +kernel

def entry62 : CheckedKLRow := ⟨62, 1, (.bridge ⟨#[8192,8191], #[8191], #[16383], 7, 7, #[[1]], #[[0,1]], []⟩ d640 d641 d646 d652)⟩
theorem checked62 : entry62.valid table rows columns.size = true := by decide +kernel

def entry63 : CheckedKLRow := ⟨63, 1, (.bridge ⟨#[16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], 5, 5, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12]], []⟩ d653 d654 d659 d659)⟩
theorem checked63 : entry63.valid table rows columns.size = true := by decide +kernel

def entry64 : CheckedKLRow := ⟨64, 1, (.bridge ⟨#[1024,897,66,34,18,10,6], #[897,66,34,18,10,6], #[1921,66,34,18,10,6], 3, 3, #[[1],[2],[3],[4],[5],[6]], #[[0,1],[2],[3],[4],[5],[6]], []⟩ d660 d661 d666 d672)⟩
theorem checked64 : entry64.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
