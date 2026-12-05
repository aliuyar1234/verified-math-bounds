import MartonPFR.KLSemantics.Klstep28.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle228 : KLCyclicWitness := ⟨1783845, 1610211, 500000, d2125, d2128, d2132, d2134, d2135, #[[2],[0,2],[1]], #[[0,1],[2],[0]]⟩
def link228 : StageRowLink := ⟨228, 1⟩
theorem cycleChecked228 : cycle228.check cycleTable = true := by decide +kernel
theorem linkChecked228 : link228.check rows columns.size cycle228.terms = true := by decide +kernel

def cycle229 : KLCyclicWitness := ⟨1783845, 1610211, 500000, d2140, d2144, d2148, d2150, d2151, #[[1],[0,1]], #[[0,1],[0]]⟩
def link229 : StageRowLink := ⟨229, 1⟩
theorem cycleChecked229 : cycle229.check cycleTable = true := by decide +kernel
theorem linkChecked229 : link229.check rows columns.size cycle229.terms = true := by decide +kernel

def cycle230 : KLCyclicWitness := ⟨763693, 3769367, 500000, d2156, d2160, d2164, d2165, d2166, #[[15],[0,1,15],[0,2,15],[0,3,15],[0,4,15],[0,5,15],[0,6,15],[0,7,15],[0,15],[8],[9],[10],[11],[12],[13],[14]], #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8],[9],[10],[11],[12],[13],[14],[15],[0]]⟩
def link230 : StageRowLink := ⟨230, 1⟩
theorem cycleChecked230 : cycle230.check cycleTable = true := by decide +kernel
theorem linkChecked230 : link230.check rows columns.size cycle230.terms = true := by decide +kernel

def cycle231 : KLCyclicWitness := ⟨2215266, 4438789, 1000000, d2171, d2175, d2178, d2180, d2181, #[[0],[1],[5],[2,3,5],[2,4,5],[2,5]], #[[0],[1],[2,5],[3,5],[4,5],[2]]⟩
def link231 : StageRowLink := ⟨231, 2⟩
theorem cycleChecked231 : cycle231.check cycleTable = true := by decide +kernel
theorem linkChecked231 : link231.check rows columns.size cycle231.terms = true := by decide +kernel

def cycle232 : KLCyclicWitness := ⟨1783845, 1610211, 500000, d2186, d2190, d2191, d2192, d2193, #[[45],[0,1,45],[0,2,45],[0,3,45],[0,4,45],[0,5,45],[0,6,45],[0,7,45],[0,8,45],[0,9,45],[0,10,45],[0,11,45],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[0,23,45],[0,24,45],[0,25,45],[0,26,45],[0,27,45],[0,28,45],[0,29,45],[0,30,45],[0,31,45],[0,32,45],[0,33,45],[0,45],[34],[35],[36],[37],[38],[39],[40],[41],[42],[43],[44]], #[[0,34],[1,34],[2,34],[3,34],[4,34],[5,34],[6,34],[7,34],[8,34],[9,34],[10,34],[11,34],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23,34],[24,34],[25,34],[26,34],[27,34],[28,34],[29,34],[30,34],[31,34],[32,34],[33,34],[35],[36],[37],[38],[39],[40],[41],[42],[43],[44],[45],[0]]⟩
def link232 : StageRowLink := ⟨232, 1⟩
theorem cycleChecked232 : cycle232.check cycleTable = true := by decide +kernel
theorem linkChecked232 : link232.check rows columns.size cycle232.terms = true := by decide +kernel

def cycle233 : KLCyclicWitness := ⟨1256096, 13887385, 1000000, d2199, d2202, d2203, d166, d158, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[22],[11,12,22],[11,13,22],[11,14,22],[11,15,22],[11,16,22],[11,17,22],[11,18,22],[11,19,22],[11,20,22],[11,21,22],[11,22]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11,22],[12,22],[13,22],[14,22],[15,22],[16,22],[17,22],[18,22],[19,22],[20,22],[21,22],[11]]⟩
def link233 : StageRowLink := ⟨233, 2⟩
theorem cycleChecked233 : cycle233.check cycleTable = true := by decide +kernel
theorem linkChecked233 : link233.check rows columns.size cycle233.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
