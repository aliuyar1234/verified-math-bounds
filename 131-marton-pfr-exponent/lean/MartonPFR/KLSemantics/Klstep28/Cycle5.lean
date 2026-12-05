import MartonPFR.KLSemantics.Klstep28.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle258 : KLCyclicWitness := ⟨2492963, 4034195, 1000000, d2802, d2806, d2809, d2811, d2812, #[[5],[0,1,5],[0,2,5],[0,5],[3],[4]], #[[0,3],[1,3],[2,3],[4],[5],[0]]⟩
def link258 : StageRowLink := ⟨258, 1⟩
theorem cycleChecked258 : cycle258.check cycleTable = true := by decide +kernel
theorem linkChecked258 : link258.check rows columns.size cycle258.terms = true := by decide +kernel

def cycle259 : KLCyclicWitness := ⟨1481304, 8113667, 1000000, d2817, d2821, d2825, d2827, d2828, #[[17],[0,1,17],[0,2,17],[0,3,17],[0,4,17],[0,5,17],[0,6,17],[0,7,17],[0,8,17],[0,17],[9],[10],[11],[12],[13],[14],[15],[16]], #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9],[10],[11],[12],[13],[14],[15],[16],[17],[0]]⟩
def link259 : StageRowLink := ⟨259, 2⟩
theorem cycleChecked259 : cycle259.check cycleTable = true := by decide +kernel
theorem linkChecked259 : link259.check rows columns.size cycle259.terms = true := by decide +kernel

def cycle260 : KLCyclicWitness := ⟨3487006, 3263909, 1000000, d2832, d2836, d2840, d2842, d2843, #[[2],[0,2],[1]], #[[0,1],[2],[0]]⟩
def link260 : StageRowLink := ⟨260, 1⟩
theorem cycleChecked260 : cycle260.check cycleTable = true := by decide +kernel
theorem linkChecked260 : link260.check rows columns.size cycle260.terms = true := by decide +kernel

def cycle261 : KLCyclicWitness := ⟨1783845, 1610211, 500000, d2848, d2849, d2851, d2852, d2853, #[[1],[0,1]], #[[0,1],[0]]⟩
def link261 : StageRowLink := ⟨261, 1⟩
theorem cycleChecked261 : cycle261.check cycleTable = true := by decide +kernel
theorem linkChecked261 : link261.check rows columns.size cycle261.terms = true := by decide +kernel

def cycle262 : KLCyclicWitness := ⟨1783845, 1610211, 500000, d2857, d2861, d1046, d2863, d2864, #[[1],[0,1]], #[[0,1],[0]]⟩
def link262 : StageRowLink := ⟨262, 1⟩
theorem cycleChecked262 : cycle262.check cycleTable = true := by decide +kernel
theorem linkChecked262 : link262.check rows columns.size cycle262.terms = true := by decide +kernel

def cycle263 : KLCyclicWitness := ⟨1171518, 20236213, 1000000, d2868, d2870, d2902, d2908, d1132, #[[15],[0,1,15],[0,2,15],[0,3,15],[0,4,15],[0,5,15],[0,6,15],[0,7,15],[0,8,15],[0,9,15],[0,10,15],[0,11,15],[0,12,15],[0,13,15],[0,14,15],[0,15]], #[[0,15],[1,15],[2,15],[3,15],[4,15],[5,15],[6,15],[7,15],[8,15],[9,15],[10,15],[11,15],[12,15],[13,15],[14,15],[0]]⟩
def link263 : StageRowLink := ⟨263, 1⟩
theorem cycleChecked263 : cycle263.check cycleTable = true := by decide +kernel
theorem linkChecked263 : link263.check rows columns.size cycle263.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
