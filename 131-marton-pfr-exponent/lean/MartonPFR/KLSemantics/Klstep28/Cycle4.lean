import MartonPFR.KLSemantics.Klstep28.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle252 : KLCyclicWitness := ⟨5667791, 2905176, 1000000, d2614, d2617, d2620, d2623, d2626, #[[0],[1],[2],[3],[4]], #[[0],[1],[2],[3],[4]]⟩
def link252 : StageRowLink := ⟨252, 1⟩
theorem cycleChecked252 : cycle252.check cycleTable = true := by decide +kernel
theorem linkChecked252 : link252.check rows columns.size cycle252.terms = true := by decide +kernel

def cycle253 : KLCyclicWitness := ⟨1783845, 1610211, 500000, d2631, d2635, d2639, d2641, d1001, #[[1],[0,1]], #[[0,1],[0]]⟩
def link253 : StageRowLink := ⟨253, 1⟩
theorem cycleChecked253 : cycle253.check cycleTable = true := by decide +kernel
theorem linkChecked253 : link253.check rows columns.size cycle253.terms = true := by decide +kernel

def cycle254 : KLCyclicWitness := ⟨1171518, 20236213, 1000000, d2646, d2650, d2714, d2721, d2724, #[[31],[0,1,31],[0,2,31],[0,3,31],[0,4,31],[0,5,31],[0,6,31],[0,7,31],[0,8,31],[0,9,31],[0,10,31],[0,11,31],[0,12,31],[0,13,31],[0,14,31],[0,15,31],[0,16,31],[0,17,31],[0,18,31],[0,19,31],[0,20,31],[0,21,31],[0,22,31],[0,23,31],[0,24,31],[0,25,31],[0,26,31],[0,27,31],[0,28,31],[0,29,31],[0,30,31],[0,31]], #[[0,31],[1,31],[2,31],[3,31],[4,31],[5,31],[6,31],[7,31],[8,31],[9,31],[10,31],[11,31],[12,31],[13,31],[14,31],[15,31],[16,31],[17,31],[18,31],[19,31],[20,31],[21,31],[22,31],[23,31],[24,31],[25,31],[26,31],[27,31],[28,31],[29,31],[30,31],[0]]⟩
def link254 : StageRowLink := ⟨254, 2⟩
theorem cycleChecked254 : cycle254.check cycleTable = true := by decide +kernel
theorem linkChecked254 : link254.check rows columns.size cycle254.terms = true := by decide +kernel

def cycle255 : KLCyclicWitness := ⟨1123456, 28589945, 1000000, d2728, d2732, d2764, d2770, d2773, #[[30],[0,1,30],[0,2,30],[0,3,30],[0,4,30],[0,5,30],[0,6,30],[0,7,30],[0,8,30],[0,9,30],[0,10,30],[0,11,30],[0,12,30],[0,13,30],[0,14,30],[0,15,30],[0,16,30],[0,17,30],[0,18,30],[0,19,30],[0,20,30],[0,21,30],[0,22,30],[0,23,30],[0,24,30],[0,25,30],[0,26,30],[0,27,30],[0,28,30],[0,29,30],[0,30]], #[[0,30],[1,30],[2,30],[3,30],[4,30],[5,30],[6,30],[7,30],[8,30],[9,30],[10,30],[11,30],[12,30],[13,30],[14,30],[15,30],[16,30],[17,30],[18,30],[19,30],[20,30],[21,30],[22,30],[23,30],[24,30],[25,30],[26,30],[27,30],[28,30],[29,30],[0]]⟩
def link255 : StageRowLink := ⟨255, 1⟩
theorem cycleChecked255 : cycle255.check cycleTable = true := by decide +kernel
theorem linkChecked255 : link255.check rows columns.size cycle255.terms = true := by decide +kernel

def cycle256 : KLCyclicWitness := ⟨1783845, 1610211, 500000, d2777, d2781, d2782, d1975, d1964, #[[2],[0,2],[1]], #[[0,1],[2],[0]]⟩
def link256 : StageRowLink := ⟨256, 1⟩
theorem cycleChecked256 : cycle256.check cycleTable = true := by decide +kernel
theorem linkChecked256 : link256.check rows columns.size cycle256.terms = true := by decide +kernel

def cycle257 : KLCyclicWitness := ⟨2016467, 4891212, 1000000, d2787, d2791, d2794, d2796, d2797, #[[7],[0,1,7],[0,2,7],[0,3,7],[0,7],[4],[5],[6]], #[[0,4],[1,4],[2,4],[3,4],[5],[6],[7],[0]]⟩
def link257 : StageRowLink := ⟨257, 1⟩
theorem cycleChecked257 : cycle257.check cycleTable = true := by decide +kernel
theorem linkChecked257 : link257.check rows columns.size cycle257.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
