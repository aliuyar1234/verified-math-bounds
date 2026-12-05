import MartonPFR.KLSemantics.Klstep28.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle264 : KLCyclicWitness := ⟨1662099, 6408155, 1000000, d2912, d2916, d2920, d2922, d2923, #[[11],[0,1,11],[0,2,11],[0,3,11],[0,4,11],[0,5,11],[0,11],[6],[7],[8],[9],[10]], #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6],[7],[8],[9],[10],[11],[0]]⟩
def link264 : StageRowLink := ⟨264, 1⟩
theorem cycleChecked264 : cycle264.check cycleTable = true := by decide +kernel
theorem linkChecked264 : link264.check rows columns.size cycle264.terms = true := by decide +kernel

def cycle265 : KLCyclicWitness := ⟨235828, 663635, 125000, d2928, d2932, d2935, d2937, d2938, #[[9],[0,1,9],[0,2,9],[0,3,9],[0,4,9],[0,9],[5],[6],[7],[8]], #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8],[9],[0]]⟩
def link265 : StageRowLink := ⟨265, 2⟩
theorem cycleChecked265 : cycle265.check cycleTable = true := by decide +kernel
theorem linkChecked265 : link265.check rows columns.size cycle265.terms = true := by decide +kernel

def cycle266 : KLCyclicWitness := ⟨1411566, 9163105, 1000000, d2942, d2946, d2950, d2951, d2954, #[[21],[0,1,21],[0,2,21],[0,3,21],[0,4,21],[0,5,21],[0,6,21],[0,7,21],[0,8,21],[0,9,21],[0,10,21],[0,21],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20]], #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[0]]⟩
def link266 : StageRowLink := ⟨266, 2⟩
theorem cycleChecked266 : cycle266.check cycleTable = true := by decide +kernel
theorem linkChecked266 : link266.check rows columns.size cycle266.terms = true := by decide +kernel

def cycle267 : KLCyclicWitness := ⟨1121003, 29148052, 1000000, d2959, d2963, d3025, d3057, d3060, #[[30],[0,1,30],[0,2,30],[0,3,30],[0,4,30],[0,5,30],[0,6,30],[0,7,30],[0,8,30],[0,9,30],[0,10,30],[0,11,30],[0,12,30],[0,13,30],[0,14,30],[0,15,30],[0,16,30],[0,17,30],[0,18,30],[0,19,30],[0,20,30],[0,21,30],[0,22,30],[0,23,30],[0,24,30],[0,25,30],[0,26,30],[0,27,30],[0,28,30],[0,29,30],[0,30]], #[[0,30],[1,30],[2,30],[3,30],[4,30],[5,30],[6,30],[7,30],[8,30],[9,30],[10,30],[11,30],[12,30],[13,30],[14,30],[15,30],[16,30],[17,30],[18,30],[19,30],[20,30],[21,30],[22,30],[23,30],[24,30],[25,30],[26,30],[27,30],[28,30],[29,30],[0]]⟩
def link267 : StageRowLink := ⟨267, 1⟩
theorem cycleChecked267 : cycle267.check cycleTable = true := by decide +kernel
theorem linkChecked267 : link267.check rows columns.size cycle267.terms = true := by decide +kernel

def cycle268 : KLCyclicWitness := ⟨1123456, 28589945, 1000000, d3064, d3068, d3076, d3083, d3086, #[[31],[0,1,31],[0,2,31],[0,3,31],[0,4,31],[0,5,31],[0,6,31],[0,7,31],[0,8,31],[0,9,31],[0,10,31],[0,11,31],[0,12,31],[0,13,31],[0,14,31],[0,15,31],[0,16,31],[0,17,31],[0,18,31],[0,19,31],[0,20,31],[0,21,31],[0,22,31],[0,23,31],[0,24,31],[0,25,31],[0,26,31],[0,27,31],[0,28,31],[0,29,31],[0,30,31],[0,31]], #[[0,31],[1,31],[2,31],[3,31],[4,31],[5,31],[6,31],[7,31],[8,31],[9,31],[10,31],[11,31],[12,31],[13,31],[14,31],[15,31],[16,31],[17,31],[18,31],[19,31],[20,31],[21,31],[22,31],[23,31],[24,31],[25,31],[26,31],[27,31],[28,31],[29,31],[30,31],[0]]⟩
def link268 : StageRowLink := ⟨268, 1⟩
theorem cycleChecked268 : cycle268.check cycleTable = true := by decide +kernel
theorem linkChecked268 : link268.check rows columns.size cycle268.terms = true := by decide +kernel

def cycle269 : KLCyclicWitness := ⟨3879579, 3118912, 1000000, d3091, d3095, d3099, d3101, d1099, #[[7],[0,1,7],[0,2,7],[3],[0,4,7],[0,5,7],[0,7],[6]], #[[0,6],[1,6],[2,6],[3],[4,6],[5,6],[7],[0]]⟩
def link269 : StageRowLink := ⟨269, 1⟩
theorem cycleChecked269 : cycle269.check cycleTable = true := by decide +kernel
theorem linkChecked269 : link269.check rows columns.size cycle269.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
