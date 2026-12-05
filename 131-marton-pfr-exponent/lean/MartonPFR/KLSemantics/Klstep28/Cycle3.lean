import MartonPFR.KLSemantics.Klstep28.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle246 : KLCyclicWitness := ⟨1783845, 1610211, 500000, d2464, d2468, d2471, d2473, d2474, #[[1],[0,1]], #[[0,1],[0]]⟩
def link246 : StageRowLink := ⟨246, 1⟩
theorem cycleChecked246 : cycle246.check cycleTable = true := by decide +kernel
theorem linkChecked246 : link246.check rows columns.size cycle246.terms = true := by decide +kernel

def cycle247 : KLCyclicWitness := ⟨1585132, 6985263, 1000000, d2479, d2483, d2484, d408, d397, #[[13],[0,1,13],[0,2,13],[0,3,13],[0,4,13],[0,5,13],[0,6,13],[0,13],[7],[8],[9],[10],[11],[12]], #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7],[8],[9],[10],[11],[12],[13],[0]]⟩
def link247 : StageRowLink := ⟨247, 2⟩
theorem cycleChecked247 : cycle247.check cycleTable = true := by decide +kernel
theorem linkChecked247 : link247.check rows columns.size cycle247.terms = true := by decide +kernel

def cycle248 : KLCyclicWitness := ⟨1177263, 19585008, 1000000, d2489, d2493, d2543, d2562, d2565, #[[24],[0,1,24],[0,2,24],[0,3,24],[0,4,24],[0,5,24],[0,6,24],[0,7,24],[0,8,24],[0,9,24],[0,10,24],[0,11,24],[0,12,24],[0,13,24],[0,14,24],[0,15,24],[0,16,24],[0,17,24],[0,18,24],[0,19,24],[0,20,24],[0,21,24],[0,22,24],[0,23,24],[0,24]], #[[0,24],[1,24],[2,24],[3,24],[4,24],[5,24],[6,24],[7,24],[8,24],[9,24],[10,24],[11,24],[12,24],[13,24],[14,24],[15,24],[16,24],[17,24],[18,24],[19,24],[20,24],[21,24],[22,24],[23,24],[0]]⟩
def link248 : StageRowLink := ⟨248, 1⟩
theorem cycleChecked248 : cycle248.check cycleTable = true := by decide +kernel
theorem linkChecked248 : link248.check rows columns.size cycle248.terms = true := by decide +kernel

def cycle249 : KLCyclicWitness := ⟨1121003, 29148052, 1000000, d2569, d2573, d2574, d2581, d2584, #[[31],[0,1,31],[0,2,31],[0,3,31],[0,4,31],[0,5,31],[0,6,31],[0,7,31],[0,8,31],[0,9,31],[0,10,31],[0,11,31],[0,12,31],[0,13,31],[0,14,31],[0,15,31],[0,16,31],[0,17,31],[0,18,31],[0,19,31],[0,20,31],[0,21,31],[0,22,31],[0,23,31],[0,24,31],[0,25,31],[0,26,31],[0,27,31],[0,28,31],[0,29,31],[0,30,31],[0,31]], #[[0,31],[1,31],[2,31],[3,31],[4,31],[5,31],[6,31],[7,31],[8,31],[9,31],[10,31],[11,31],[12,31],[13,31],[14,31],[15,31],[16,31],[17,31],[18,31],[19,31],[20,31],[21,31],[22,31],[23,31],[24,31],[25,31],[26,31],[27,31],[28,31],[29,31],[30,31],[0]]⟩
def link249 : StageRowLink := ⟨249, 1⟩
theorem cycleChecked249 : cycle249.check cycleTable = true := by decide +kernel
theorem linkChecked249 : link249.check rows columns.size cycle249.terms = true := by decide +kernel

def cycle250 : KLCyclicWitness := ⟨2735650, 3789887, 1000000, d2589, d2592, d2593, d1486, d1478, #[[0],[3],[1,2,3],[1,3]], #[[0],[1,3],[2,3],[1]]⟩
def link250 : StageRowLink := ⟨250, 2⟩
theorem cycleChecked250 : cycle250.check cycleTable = true := by decide +kernel
theorem linkChecked250 : link250.check rows columns.size cycle250.terms = true := by decide +kernel

def cycle251 : KLCyclicWitness := ⟨3585447, 3211815, 1000000, d2598, d2601, d2605, d2607, d2608, #[[3],[0,1,3],[0,3],[2]], #[[0,2],[1,2],[3],[0]]⟩
def link251 : StageRowLink := ⟨251, 1⟩
theorem cycleChecked251 : cycle251.check cycleTable = true := by decide +kernel
theorem linkChecked251 : link251.check rows columns.size cycle251.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
