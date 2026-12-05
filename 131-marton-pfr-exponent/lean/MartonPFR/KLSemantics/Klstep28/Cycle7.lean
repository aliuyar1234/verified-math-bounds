import MartonPFR.KLSemantics.Klstep28.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle270 : KLCyclicWitness := ⟨1783845, 1610211, 500000, d3106, d3110, d3113, d3115, d3116, #[[3],[0,3],[1],[2]], #[[0,1],[2],[3],[0]]⟩
def link270 : StageRowLink := ⟨270, 1⟩
theorem cycleChecked270 : cycle270.check cycleTable = true := by decide +kernel
theorem linkChecked270 : link270.check rows columns.size cycle270.terms = true := by decide +kernel

def cycle271 : KLCyclicWitness := ⟨3601903, 3204688, 1000000, d3121, d3125, d3129, d3131, d1115, #[[1],[0,1]], #[[0,1],[0]]⟩
def link271 : StageRowLink := ⟨271, 1⟩
theorem cycleChecked271 : cycle271.check cycleTable = true := by decide +kernel
theorem linkChecked271 : link271.check rows columns.size cycle271.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
