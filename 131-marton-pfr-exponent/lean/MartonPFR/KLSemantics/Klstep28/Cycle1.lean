import MartonPFR.KLSemantics.Klstep28.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle234 : KLCyclicWitness := ⟨1121003, 29148052, 1000000, d2208, d2212, d2239, d2246, d2249, #[[31],[0,1,31],[0,2,31],[0,3,31],[0,4,31],[0,5,31],[0,6,31],[0,7,31],[0,8,31],[0,9,31],[0,10,31],[0,11,31],[0,12,31],[0,13,31],[0,14,31],[0,15,31],[0,16,31],[0,17,31],[0,18,31],[0,19,31],[0,20,31],[0,21,31],[0,22,31],[0,23,31],[0,24,31],[0,25,31],[0,26,31],[0,27,31],[0,28,31],[0,29,31],[0,30,31],[0,31]], #[[0,31],[1,31],[2,31],[3,31],[4,31],[5,31],[6,31],[7,31],[8,31],[9,31],[10,31],[11,31],[12,31],[13,31],[14,31],[15,31],[16,31],[17,31],[18,31],[19,31],[20,31],[21,31],[22,31],[23,31],[24,31],[25,31],[26,31],[27,31],[28,31],[29,31],[30,31],[0]]⟩
def link234 : StageRowLink := ⟨234, 1⟩
theorem cycleChecked234 : cycle234.check cycleTable = true := by decide +kernel
theorem linkChecked234 : link234.check rows columns.size cycle234.terms = true := by decide +kernel

def cycle235 : KLCyclicWitness := ⟨1121003, 29148052, 1000000, d2252, d2256, d2257, d2263, d2266, #[[30],[0,1,30],[0,2,30],[0,3,30],[0,4,30],[0,5,30],[0,6,30],[0,7,30],[0,8,30],[0,9,30],[0,10,30],[0,11,30],[0,12,30],[0,13,30],[0,14,30],[0,15,30],[0,16,30],[0,17,30],[0,18,30],[0,19,30],[0,20,30],[0,21,30],[0,22,30],[0,23,30],[0,24,30],[0,25,30],[0,26,30],[0,27,30],[0,28,30],[0,29,30],[0,30]], #[[0,30],[1,30],[2,30],[3,30],[4,30],[5,30],[6,30],[7,30],[8,30],[9,30],[10,30],[11,30],[12,30],[13,30],[14,30],[15,30],[16,30],[17,30],[18,30],[19,30],[20,30],[21,30],[22,30],[23,30],[24,30],[25,30],[26,30],[27,30],[28,30],[29,30],[0]]⟩
def link235 : StageRowLink := ⟨235, 1⟩
theorem cycleChecked235 : cycle235.check cycleTable = true := by decide +kernel
theorem linkChecked235 : link235.check rows columns.size cycle235.terms = true := by decide +kernel

def cycle236 : KLCyclicWitness := ⟨1783845, 1610211, 500000, d2271, d2275, d2278, d2280, d2281, #[[3],[0,3],[1],[2]], #[[0,1],[2],[3],[0]]⟩
def link236 : StageRowLink := ⟨236, 1⟩
theorem cycleChecked236 : cycle236.check cycleTable = true := by decide +kernel
theorem linkChecked236 : link236.check rows columns.size cycle236.terms = true := by decide +kernel

def cycle237 : KLCyclicWitness := ⟨1783845, 1610211, 500000, d2284, d2287, d2288, d2290, d2291, #[[1],[0,1]], #[[0,1],[0]]⟩
def link237 : StageRowLink := ⟨237, 1⟩
theorem cycleChecked237 : cycle237.check cycleTable = true := by decide +kernel
theorem linkChecked237 : link237.check rows columns.size cycle237.terms = true := by decide +kernel

def cycle238 : KLCyclicWitness := ⟨3487006, 3263909, 1000000, d2296, d2300, d2304, d2306, d2307, #[[3],[0,1,3],[0,3],[2]], #[[0,2],[1,2],[3],[0]]⟩
def link238 : StageRowLink := ⟨238, 2⟩
theorem cycleChecked238 : cycle238.check cycleTable = true := by decide +kernel
theorem linkChecked238 : link238.check rows columns.size cycle238.terms = true := by decide +kernel

def cycle239 : KLCyclicWitness := ⟨1807513, 5624479, 1000000, d2312, d2316, d2319, d2320, d2321, #[[9],[0,1,9],[0,2,9],[0,3,9],[0,4,9],[0,9],[5],[6],[7],[8]], #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8],[9],[0]]⟩
def link239 : StageRowLink := ⟨239, 1⟩
theorem cycleChecked239 : cycle239.check cycleTable = true := by decide +kernel
theorem linkChecked239 : link239.check rows columns.size cycle239.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
