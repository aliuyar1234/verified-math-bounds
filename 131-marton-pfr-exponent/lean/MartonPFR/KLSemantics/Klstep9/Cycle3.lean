import MartonPFR.KLSemantics.Klstep9.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle240 : KLCyclicWitness := ⟨23788288396845, 21472809379611, 6666500000000, d2397, d2401, d2404, d2406, d2407, #[[1],[0,1]], #[[0,1],[0]]⟩
def link240 : StageRowLink := ⟨240, 1⟩
theorem cycleChecked240 : cycle240.check cycleTable = true := by decide +kernel
theorem linkChecked240 : link240.check rows columns.size cycle240.terms = true := by decide +kernel

def cycle241 : KLCyclicWitness := ⟨21138370857932, 93151283195463, 13333000000000, d2412, d2416, d2417, d1846, d1842, #[[13],[0,1,13],[0,2,13],[0,3,13],[0,4,13],[0,5,13],[0,6,13],[0,13],[7],[8],[9],[10],[11],[12]], #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7],[8],[9],[10],[11],[12],[13],[0]]⟩
def link241 : StageRowLink := ⟨241, 2⟩
theorem cycleChecked241 : cycle241.check cycleTable = true := by decide +kernel
theorem linkChecked241 : link241.check rows columns.size cycle241.terms = true := by decide +kernel

def cycle242 : KLCyclicWitness := ⟨15699274187463, 261173935268208, 13333000000000, d2422, d2426, d2476, d2495, d2498, #[[24],[0,1,24],[0,2,24],[0,3,24],[0,4,24],[0,5,24],[0,6,24],[0,7,24],[0,8,24],[0,9,24],[0,10,24],[0,11,24],[0,12,24],[0,13,24],[0,14,24],[0,15,24],[0,16,24],[0,17,24],[0,18,24],[0,19,24],[0,20,24],[0,21,24],[0,22,24],[0,23,24],[0,24]], #[[0,24],[1,24],[2,24],[3,24],[4,24],[5,24],[6,24],[7,24],[8,24],[9,24],[10,24],[11,24],[12,24],[13,24],[14,24],[15,24],[16,24],[17,24],[18,24],[19,24],[20,24],[21,24],[22,24],[23,24],[0]]⟩
def link242 : StageRowLink := ⟨242, 1⟩
theorem cycleChecked242 : cycle242.check cycleTable = true := by decide +kernel
theorem linkChecked242 : link242.check rows columns.size cycle242.terms = true := by decide +kernel

def cycle243 : KLCyclicWitness := ⟨14949024527203, 388700961788852, 13333000000000, d2502, d2506, d2507, d2514, d2517, #[[31],[0,1,31],[0,2,31],[0,3,31],[0,4,31],[0,5,31],[0,6,31],[0,7,31],[0,8,31],[0,9,31],[0,10,31],[0,11,31],[0,12,31],[0,13,31],[0,14,31],[0,15,31],[0,16,31],[0,17,31],[0,18,31],[0,19,31],[0,20,31],[0,21,31],[0,22,31],[0,23,31],[0,24,31],[0,25,31],[0,26,31],[0,27,31],[0,28,31],[0,29,31],[0,30,31],[0,31]], #[[0,31],[1,31],[2,31],[3,31],[4,31],[5,31],[6,31],[7,31],[8,31],[9,31],[10,31],[11,31],[12,31],[13,31],[14,31],[15,31],[16,31],[17,31],[18,31],[19,31],[20,31],[21,31],[22,31],[23,31],[24,31],[25,31],[26,31],[27,31],[28,31],[29,31],[30,31],[0]]⟩
def link243 : StageRowLink := ⟨243, 1⟩
theorem cycleChecked243 : cycle243.check cycleTable = true := by decide +kernel
theorem linkChecked243 : link243.check rows columns.size cycle243.terms = true := by decide +kernel

def cycle244 : KLCyclicWitness := ⟨36480989745650, 50539662889687, 13333000000000, d2522, d2525, d2526, d1359, d1351, #[[0],[3],[1,2,3],[1,3]], #[[0],[1,3],[2,3],[1]]⟩
def link244 : StageRowLink := ⟨244, 2⟩
theorem cycleChecked244 : cycle244.check cycleTable = true := by decide +kernel
theorem linkChecked244 : link244.check rows columns.size cycle244.terms = true := by decide +kernel

def cycle245 : KLCyclicWitness := ⟨47813373509247, 42830840962815, 13333000000000, d2531, d2534, d2538, d2540, d2541, #[[3],[0,1,3],[0,3],[2]], #[[0,2],[1,2],[3],[0]]⟩
def link245 : StageRowLink := ⟨245, 1⟩
theorem cycleChecked245 : cycle245.check cycleTable = true := by decide +kernel
theorem linkChecked245 : link245.check rows columns.size cycle245.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
