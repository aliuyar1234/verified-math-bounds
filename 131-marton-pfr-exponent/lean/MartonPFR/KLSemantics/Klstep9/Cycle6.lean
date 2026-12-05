import MartonPFR.KLSemantics.Klstep9.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle258 : KLCyclicWitness := ⟨22164756666699, 85455316595155, 13333000000000, d2839, d2843, d2847, d2849, d2850, #[[11],[0,1,11],[0,2,11],[0,3,11],[0,4,11],[0,5,11],[0,11],[6],[7],[8],[9],[10]], #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6],[7],[8],[9],[10],[11],[0]]⟩
def link258 : StageRowLink := ⟨258, 1⟩
theorem cycleChecked258 : cycle258.check cycleTable = true := by decide +kernel
theorem linkChecked258 : link258.check rows columns.size cycle258.terms = true := by decide +kernel

def cycle259 : KLCyclicWitness := ⟨3144860947028, 8849838842635, 1666625000000, d2855, d2859, d2862, d2864, d2865, #[[9],[0,1,9],[0,2,9],[0,3,9],[0,4,9],[0,9],[5],[6],[7],[8]], #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8],[9],[0]]⟩
def link259 : StageRowLink := ⟨259, 2⟩
theorem cycleChecked259 : cycle259.check cycleTable = true := by decide +kernel
theorem linkChecked259 : link259.check rows columns.size cycle259.terms = true := by decide +kernel

def cycle260 : KLCyclicWitness := ⟨18823798647966, 122193679580105, 13333000000000, d2869, d2873, d2877, d2878, d2881, #[[21],[0,1,21],[0,2,21],[0,3,21],[0,4,21],[0,5,21],[0,6,21],[0,7,21],[0,8,21],[0,9,21],[0,10,21],[0,21],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20]], #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[0]]⟩
def link260 : StageRowLink := ⟨260, 2⟩
theorem cycleChecked260 : cycle260.check cycleTable = true := by decide +kernel
theorem linkChecked260 : link260.check rows columns.size cycle260.terms = true := by decide +kernel

def cycle261 : KLCyclicWitness := ⟨14949024527203, 388700961788852, 13333000000000, d2886, d2890, d2952, d2984, d2987, #[[30],[0,1,30],[0,2,30],[0,3,30],[0,4,30],[0,5,30],[0,6,30],[0,7,30],[0,8,30],[0,9,30],[0,10,30],[0,11,30],[0,12,30],[0,13,30],[0,14,30],[0,15,30],[0,16,30],[0,17,30],[0,18,30],[0,19,30],[0,20,30],[0,21,30],[0,22,30],[0,23,30],[0,24,30],[0,25,30],[0,26,30],[0,27,30],[0,28,30],[0,29,30],[0,30]], #[[0,30],[1,30],[2,30],[3,30],[4,30],[5,30],[6,30],[7,30],[8,30],[9,30],[10,30],[11,30],[12,30],[13,30],[14,30],[15,30],[16,30],[17,30],[18,30],[19,30],[20,30],[21,30],[22,30],[23,30],[24,30],[25,30],[26,30],[27,30],[28,30],[29,30],[0]]⟩
def link261 : StageRowLink := ⟨261, 1⟩
theorem cycleChecked261 : cycle261.check cycleTable = true := by decide +kernel
theorem linkChecked261 : link261.check rows columns.size cycle261.terms = true := by decide +kernel

def cycle262 : KLCyclicWitness := ⟨14981736265856, 381258381142945, 13333000000000, d2991, d2995, d3003, d3010, d3013, #[[31],[0,1,31],[0,2,31],[0,3,31],[0,4,31],[0,5,31],[0,6,31],[0,7,31],[0,8,31],[0,9,31],[0,10,31],[0,11,31],[0,12,31],[0,13,31],[0,14,31],[0,15,31],[0,16,31],[0,17,31],[0,18,31],[0,19,31],[0,20,31],[0,21,31],[0,22,31],[0,23,31],[0,24,31],[0,25,31],[0,26,31],[0,27,31],[0,28,31],[0,29,31],[0,30,31],[0,31]], #[[0,31],[1,31],[2,31],[3,31],[4,31],[5,31],[6,31],[7,31],[8,31],[9,31],[10,31],[11,31],[12,31],[13,31],[14,31],[15,31],[16,31],[17,31],[18,31],[19,31],[20,31],[21,31],[22,31],[23,31],[24,31],[25,31],[26,31],[27,31],[28,31],[29,31],[30,31],[0]]⟩
def link262 : StageRowLink := ⟨262, 1⟩
theorem cycleChecked262 : cycle262.check cycleTable = true := by decide +kernel
theorem linkChecked262 : link262.check rows columns.size cycle262.terms = true := by decide +kernel

def cycle263 : KLCyclicWitness := ⟨51735741676179, 41591942203712, 13333000000000, d3018, d3022, d3026, d3028, d966, #[[7],[0,1,7],[0,2,7],[3],[0,4,7],[0,5,7],[0,7],[6]], #[[0,6],[1,6],[2,6],[3],[4,6],[5,6],[7],[0]]⟩
def link263 : StageRowLink := ⟨263, 1⟩
theorem cycleChecked263 : cycle263.check cycleTable = true := by decide +kernel
theorem linkChecked263 : link263.check rows columns.size cycle263.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
