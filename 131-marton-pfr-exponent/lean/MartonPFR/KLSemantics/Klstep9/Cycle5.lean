import MartonPFR.KLSemantics.Klstep9.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle252 : KLCyclicWitness := ⟨33244661283163, 53797608037195, 13333000000000, d2730, d2734, d2737, d2739, d2740, #[[5],[0,1,5],[0,2,5],[0,5],[3],[4]], #[[0,3],[1,3],[2,3],[4],[5],[0]]⟩
def link252 : StageRowLink := ⟨252, 1⟩
theorem cycleChecked252 : cycle252.check cycleTable = true := by decide +kernel
theorem linkChecked252 : link252.check rows columns.size cycle252.terms = true := by decide +kernel

def cycle253 : KLCyclicWitness := ⟨19753782842904, 108199003025467, 13333000000000, d2745, d2749, d2753, d2754, d2755, #[[17],[0,1,17],[0,2,17],[0,3,17],[0,4,17],[0,5,17],[0,6,17],[0,7,17],[0,8,17],[0,17],[9],[10],[11],[12],[13],[14],[15],[16]], #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9],[10],[11],[12],[13],[14],[15],[16],[17],[0]]⟩
def link253 : StageRowLink := ⟨253, 2⟩
theorem cycleChecked253 : cycle253.check cycleTable = true := by decide +kernel
theorem linkChecked253 : link253.check rows columns.size cycle253.terms = true := by decide +kernel

def cycle254 : KLCyclicWitness := ⟨46500623299406, 43525535342509, 13333000000000, d2759, d2763, d2767, d2769, d2770, #[[2],[0,2],[1]], #[[0,1],[2],[0]]⟩
def link254 : StageRowLink := ⟨254, 1⟩
theorem cycleChecked254 : cycle254.check cycleTable = true := by decide +kernel
theorem linkChecked254 : link254.check rows columns.size cycle254.terms = true := by decide +kernel

def cycle255 : KLCyclicWitness := ⟨23788288396845, 21472809379611, 6666500000000, d2775, d2776, d2778, d2779, d2780, #[[1],[0,1]], #[[0,1],[0]]⟩
def link255 : StageRowLink := ⟨255, 1⟩
theorem cycleChecked255 : cycle255.check cycleTable = true := by decide +kernel
theorem linkChecked255 : link255.check rows columns.size cycle255.terms = true := by decide +kernel

def cycle256 : KLCyclicWitness := ⟨23788288396845, 21472809379611, 6666500000000, d2784, d2788, d913, d2790, d2791, #[[1],[0,1]], #[[0,1],[0]]⟩
def link256 : StageRowLink := ⟨256, 1⟩
theorem cycleChecked256 : cycle256.check cycleTable = true := by decide +kernel
theorem linkChecked256 : link256.check rows columns.size cycle256.terms = true := by decide +kernel

def cycle257 : KLCyclicWitness := ⟨15622662308718, 269858015076413, 13333000000000, d2795, d2797, d2829, d2835, d1001, #[[15],[0,1,15],[0,2,15],[0,3,15],[0,4,15],[0,5,15],[0,6,15],[0,7,15],[0,8,15],[0,9,15],[0,10,15],[0,11,15],[0,12,15],[0,13,15],[0,14,15],[0,15]], #[[0,15],[1,15],[2,15],[3,15],[4,15],[5,15],[6,15],[7,15],[8,15],[9,15],[10,15],[11,15],[12,15],[13,15],[14,15],[0]]⟩
def link257 : StageRowLink := ⟨257, 1⟩
theorem cycleChecked257 : cycle257.check cycleTable = true := by decide +kernel
theorem linkChecked257 : link257.check rows columns.size cycle257.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
