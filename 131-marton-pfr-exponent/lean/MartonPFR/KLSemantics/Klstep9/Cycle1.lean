import MartonPFR.KLSemantics.Klstep9.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle228 : KLCyclicWitness := ⟨14949024527203, 388700961788852, 13333000000000, d2109, d2113, d2140, d2147, d2150, #[[31],[0,1,31],[0,2,31],[0,3,31],[0,4,31],[0,5,31],[0,6,31],[0,7,31],[0,8,31],[0,9,31],[0,10,31],[0,11,31],[0,12,31],[0,13,31],[0,14,31],[0,15,31],[0,16,31],[0,17,31],[0,18,31],[0,19,31],[0,20,31],[0,21,31],[0,22,31],[0,23,31],[0,24,31],[0,25,31],[0,26,31],[0,27,31],[0,28,31],[0,29,31],[0,30,31],[0,31]], #[[0,31],[1,31],[2,31],[3,31],[4,31],[5,31],[6,31],[7,31],[8,31],[9,31],[10,31],[11,31],[12,31],[13,31],[14,31],[15,31],[16,31],[17,31],[18,31],[19,31],[20,31],[21,31],[22,31],[23,31],[24,31],[25,31],[26,31],[27,31],[28,31],[29,31],[30,31],[0]]⟩
def link228 : StageRowLink := ⟨228, 1⟩
theorem cycleChecked228 : cycle228.check cycleTable = true := by decide +kernel
theorem linkChecked228 : link228.check rows columns.size cycle228.terms = true := by decide +kernel

def cycle229 : KLCyclicWitness := ⟨14949024527203, 388700961788852, 13333000000000, d2153, d2157, d2158, d2164, d2167, #[[30],[0,1,30],[0,2,30],[0,3,30],[0,4,30],[0,5,30],[0,6,30],[0,7,30],[0,8,30],[0,9,30],[0,10,30],[0,11,30],[0,12,30],[0,13,30],[0,14,30],[0,15,30],[0,16,30],[0,17,30],[0,18,30],[0,19,30],[0,20,30],[0,21,30],[0,22,30],[0,23,30],[0,24,30],[0,25,30],[0,26,30],[0,27,30],[0,28,30],[0,29,30],[0,30]], #[[0,30],[1,30],[2,30],[3,30],[4,30],[5,30],[6,30],[7,30],[8,30],[9,30],[10,30],[11,30],[12,30],[13,30],[14,30],[15,30],[16,30],[17,30],[18,30],[19,30],[20,30],[21,30],[22,30],[23,30],[24,30],[25,30],[26,30],[27,30],[28,30],[29,30],[0]]⟩
def link229 : StageRowLink := ⟨229, 1⟩
theorem cycleChecked229 : cycle229.check cycleTable = true := by decide +kernel
theorem linkChecked229 : link229.check rows columns.size cycle229.terms = true := by decide +kernel

def cycle230 : KLCyclicWitness := ⟨23788288396845, 21472809379611, 6666500000000, d2172, d2176, d2179, d2181, d2182, #[[3],[0,3],[1],[2]], #[[0,1],[2],[3],[0]]⟩
def link230 : StageRowLink := ⟨230, 1⟩
theorem cycleChecked230 : cycle230.check cycleTable = true := by decide +kernel
theorem linkChecked230 : link230.check rows columns.size cycle230.terms = true := by decide +kernel

def cycle231 : KLCyclicWitness := ⟨23788288396845, 21472809379611, 6666500000000, d2186, d2189, d2192, d2194, d2195, #[[1],[0,1]], #[[0,1],[0]]⟩
def link231 : StageRowLink := ⟨231, 1⟩
theorem cycleChecked231 : cycle231.check cycleTable = true := by decide +kernel
theorem linkChecked231 : link231.check rows columns.size cycle231.terms = true := by decide +kernel

def cycle232 : KLCyclicWitness := ⟨46500623299406, 43525535342509, 13333000000000, d2200, d2204, d2208, d2210, d2211, #[[3],[0,1,3],[0,3],[2]], #[[0,2],[1,2],[3],[0]]⟩
def link232 : StageRowLink := ⟨232, 2⟩
theorem cycleChecked232 : cycle232.check cycleTable = true := by decide +kernel
theorem linkChecked232 : link232.check rows columns.size cycle232.terms = true := by decide +kernel

def cycle233 : KLCyclicWitness := ⟨24103910667713, 75004682881079, 13333000000000, d2216, d2220, d2223, d2224, d2225, #[[9],[0,1,9],[0,2,9],[0,3,9],[0,4,9],[0,9],[5],[6],[7],[8]], #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8],[9],[0]]⟩
def link233 : StageRowLink := ⟨233, 1⟩
theorem cycleChecked233 : cycle233.check cycleTable = true := by decide +kernel
theorem linkChecked233 : link233.check rows columns.size cycle233.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
