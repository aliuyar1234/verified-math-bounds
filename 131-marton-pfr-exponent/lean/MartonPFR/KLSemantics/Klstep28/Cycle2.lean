import MartonPFR.KLSemantics.Klstep28.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle240 : KLCyclicWitness := ⟨526801, 1163650, 250000, d2325, d2329, d2330, d1930, d1921, #[[7],[0,1,7],[0,2,7],[0,3,7],[0,7],[4],[5],[6]], #[[0,4],[1,4],[2,4],[3,4],[5],[6],[7],[0]]⟩
def link240 : StageRowLink := ⟨240, 1⟩
theorem cycleChecked240 : cycle240.check cycleTable = true := by decide +kernel
theorem linkChecked240 : link240.check rows columns.size cycle240.terms = true := by decide +kernel

def cycle241 : KLCyclicWitness := ⟨1171518, 20236213, 1000000, d2334, d2337, d2376, d2404, d2407, #[[30],[0,1,30],[0,2,30],[0,3,30],[0,4,30],[0,5,30],[0,6,30],[0,7,30],[0,8,30],[0,9,30],[0,10,30],[0,11,30],[0,12,30],[0,13,30],[0,14,30],[0,15,30],[0,16,30],[0,17,30],[0,18,30],[0,19,30],[0,20,30],[0,21,30],[0,22,30],[0,23,30],[0,24,30],[0,25,30],[0,26,30],[0,27,30],[0,28,30],[0,29,30],[0,30]], #[[0,30],[1,30],[2,30],[3,30],[4,30],[5,30],[6,30],[7,30],[8,30],[9,30],[10,30],[11,30],[12,30],[13,30],[14,30],[15,30],[16,30],[17,30],[18,30],[19,30],[20,30],[21,30],[22,30],[23,30],[24,30],[25,30],[26,30],[27,30],[28,30],[29,30],[0]]⟩
def link241 : StageRowLink := ⟨241, 2⟩
theorem cycleChecked241 : cycle241.check cycleTable = true := by decide +kernel
theorem linkChecked241 : link241.check rows columns.size cycle241.terms = true := by decide +kernel

def cycle242 : KLCyclicWitness := ⟨1341352, 10706833, 1000000, d2412, d2416, d2420, d2421, d2424, #[[29],[0,1,29],[0,2,29],[0,3,29],[0,4,29],[0,5,29],[0,6,29],[0,7,29],[0,8,29],[0,9,29],[0,10,29],[0,11,29],[0,12,29],[0,13,29],[0,14,29],[0,29],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28]], #[[0,15],[1,15],[2,15],[3,15],[4,15],[5,15],[6,15],[7,15],[8,15],[9,15],[10,15],[11,15],[12,15],[13,15],[14,15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28],[29],[0]]⟩
def link242 : StageRowLink := ⟨242, 2⟩
theorem cycleChecked242 : cycle242.check cycleTable = true := by decide +kernel
theorem linkChecked242 : link242.check rows columns.size cycle242.terms = true := by decide +kernel

def cycle243 : KLCyclicWitness := ⟨3932517, 3107644, 1000000, d2428, d2431, d2434, d2436, d2437, #[[1],[0,1]], #[[0,1],[0]]⟩
def link243 : StageRowLink := ⟨243, 1⟩
theorem cycleChecked243 : cycle243.check cycleTable = true := by decide +kernel
theorem linkChecked243 : link243.check rows columns.size cycle243.terms = true := by decide +kernel

def cycle244 : KLCyclicWitness := ⟨5667791, 2905176, 1000000, d2439, d2440, d2442, d2444, d1139, #[[0]], #[[0]]⟩
def link244 : StageRowLink := ⟨244, 1⟩
theorem cycleChecked244 : cycle244.check cycleTable = true := by decide +kernel
theorem linkChecked244 : link244.check rows columns.size cycle244.terms = true := by decide +kernel

def cycle245 : KLCyclicWitness := ⟨2411317, 4140303, 1000000, d2449, d2453, d2457, d2459, d2460, #[[0],[1],[5],[2,3,5],[2,4,5],[2,5]], #[[0],[1],[2,5],[3,5],[4,5],[2]]⟩
def link245 : StageRowLink := ⟨245, 1⟩
theorem cycleChecked245 : cycle245.check cycleTable = true := by decide +kernel
theorem linkChecked245 : link245.check rows columns.size cycle245.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
