import MartonPFR.KLSemantics.Klstep9.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle246 : KLCyclicWitness := ⟨75582265769191, 38741686935576, 13333000000000, d2547, d2550, d2553, d2556, d2559, #[[0],[1],[2],[3],[4]], #[[0],[1],[2],[3],[4]]⟩
def link246 : StageRowLink := ⟨246, 1⟩
theorem cycleChecked246 : cycle246.check cycleTable = true := by decide +kernel
theorem linkChecked246 : link246.check rows columns.size cycle246.terms = true := by decide +kernel

def cycle247 : KLCyclicWitness := ⟨23788288396845, 21472809379611, 6666500000000, d2564, d2568, d2569, d866, d867, #[[1],[0,1]], #[[0,1],[0]]⟩
def link247 : StageRowLink := ⟨247, 1⟩
theorem cycleChecked247 : cycle247.check cycleTable = true := by decide +kernel
theorem linkChecked247 : link247.check rows columns.size cycle247.terms = true := by decide +kernel

def cycle248 : KLCyclicWitness := ⟨15622662308718, 269858015076413, 13333000000000, d2574, d2578, d2642, d2649, d2652, #[[31],[0,1,31],[0,2,31],[0,3,31],[0,4,31],[0,5,31],[0,6,31],[0,7,31],[0,8,31],[0,9,31],[0,10,31],[0,11,31],[0,12,31],[0,13,31],[0,14,31],[0,15,31],[0,16,31],[0,17,31],[0,18,31],[0,19,31],[0,20,31],[0,21,31],[0,22,31],[0,23,31],[0,24,31],[0,25,31],[0,26,31],[0,27,31],[0,28,31],[0,29,31],[0,30,31],[0,31]], #[[0,31],[1,31],[2,31],[3,31],[4,31],[5,31],[6,31],[7,31],[8,31],[9,31],[10,31],[11,31],[12,31],[13,31],[14,31],[15,31],[16,31],[17,31],[18,31],[19,31],[20,31],[21,31],[22,31],[23,31],[24,31],[25,31],[26,31],[27,31],[28,31],[29,31],[30,31],[0]]⟩
def link248 : StageRowLink := ⟨248, 2⟩
theorem cycleChecked248 : cycle248.check cycleTable = true := by decide +kernel
theorem linkChecked248 : link248.check rows columns.size cycle248.terms = true := by decide +kernel

def cycle249 : KLCyclicWitness := ⟨14981736265856, 381258381142945, 13333000000000, d2656, d2660, d2692, d2698, d2701, #[[30],[0,1,30],[0,2,30],[0,3,30],[0,4,30],[0,5,30],[0,6,30],[0,7,30],[0,8,30],[0,9,30],[0,10,30],[0,11,30],[0,12,30],[0,13,30],[0,14,30],[0,15,30],[0,16,30],[0,17,30],[0,18,30],[0,19,30],[0,20,30],[0,21,30],[0,22,30],[0,23,30],[0,24,30],[0,25,30],[0,26,30],[0,27,30],[0,28,30],[0,29,30],[0,30]], #[[0,30],[1,30],[2,30],[3,30],[4,30],[5,30],[6,30],[7,30],[8,30],[9,30],[10,30],[11,30],[12,30],[13,30],[14,30],[15,30],[16,30],[17,30],[18,30],[19,30],[20,30],[21,30],[22,30],[23,30],[24,30],[25,30],[26,30],[27,30],[28,30],[29,30],[0]]⟩
def link249 : StageRowLink := ⟨249, 1⟩
theorem cycleChecked249 : cycle249.check cycleTable = true := by decide +kernel
theorem linkChecked249 : link249.check rows columns.size cycle249.terms = true := by decide +kernel

def cycle250 : KLCyclicWitness := ⟨23788288396845, 21472809379611, 6666500000000, d2705, d2709, d2710, d1858, d1847, #[[2],[0,2],[1]], #[[0,1],[2],[0]]⟩
def link250 : StageRowLink := ⟨250, 1⟩
theorem cycleChecked250 : cycle250.check cycleTable = true := by decide +kernel
theorem linkChecked250 : link250.check rows columns.size cycle250.terms = true := by decide +kernel

def cycle251 : KLCyclicWitness := ⟨26890396048267, 65226273396012, 13333000000000, d2715, d2719, d2722, d2724, d2725, #[[7],[0,1,7],[0,2,7],[0,3,7],[0,7],[4],[5],[6]], #[[0,4],[1,4],[2,4],[3,4],[5],[6],[7],[0]]⟩
def link251 : StageRowLink := ⟨251, 1⟩
theorem cycleChecked251 : cycle251.check cycleTable = true := by decide +kernel
theorem linkChecked251 : link251.check rows columns.size cycle251.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
