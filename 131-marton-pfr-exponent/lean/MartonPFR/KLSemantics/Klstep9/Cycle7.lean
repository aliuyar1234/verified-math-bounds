import MartonPFR.KLSemantics.Klstep9.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle264 : KLCyclicWitness := ⟨23788288396845, 21472809379611, 6666500000000, d3033, d3037, d3040, d3042, d3043, #[[3],[0,3],[1],[2]], #[[0,1],[2],[3],[0]]⟩
def link264 : StageRowLink := ⟨264, 1⟩
theorem cycleChecked264 : cycle264.check cycleTable = true := by decide +kernel
theorem linkChecked264 : link264.check rows columns.size cycle264.terms = true := by decide +kernel

def cycle265 : KLCyclicWitness := ⟨48032820868103, 42735799559888, 13333000000000, d3048, d3052, d3056, d3058, d982, #[[1],[0,1]], #[[0,1],[0]]⟩
def link265 : StageRowLink := ⟨265, 1⟩
theorem cycleChecked265 : cycle265.check cycleTable = true := by decide +kernel
theorem linkChecked265 : link265.check rows columns.size cycle265.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
