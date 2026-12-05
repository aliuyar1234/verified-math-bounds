import MartonPFR.KLSemantics.Klstep9.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle222 : KLCyclicWitness := ⟨23788288396845, 21472809379611, 6666500000000, d2026, d2029, d2033, d2035, d2036, #[[2],[0,2],[1]], #[[0,1],[2],[0]]⟩
def link222 : StageRowLink := ⟨222, 1⟩
theorem cycleChecked222 : cycle222.check cycleTable = true := by decide +kernel
theorem linkChecked222 : link222.check rows columns.size cycle222.terms = true := by decide +kernel

def cycle223 : KLCyclicWitness := ⟨23788288396845, 21472809379611, 6666500000000, d2041, d2045, d2049, d2051, d2052, #[[1],[0,1]], #[[0,1],[0]]⟩
def link223 : StageRowLink := ⟨223, 1⟩
theorem cycleChecked223 : cycle223.check cycleTable = true := by decide +kernel
theorem linkChecked223 : link223.check rows columns.size cycle223.terms = true := by decide +kernel

def cycle224 : KLCyclicWitness := ⟨10184152395893, 50266020461167, 6666500000000, d2057, d2061, d2065, d2066, d2067, #[[15],[0,1,15],[0,2,15],[0,3,15],[0,4,15],[0,5,15],[0,6,15],[0,7,15],[0,15],[8],[9],[10],[11],[12],[13],[14]], #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8],[9],[10],[11],[12],[13],[14],[15],[0]]⟩
def link224 : StageRowLink := ⟨224, 1⟩
theorem cycleChecked224 : cycle224.check cycleTable = true := by decide +kernel
theorem linkChecked224 : link224.check rows columns.size cycle224.terms = true := by decide +kernel

def cycle225 : KLCyclicWitness := ⟨29541460431666, 59193031269389, 13333000000000, d2072, d2076, d2079, d2081, d2082, #[[0],[1],[5],[2,3,5],[2,4,5],[2,5]], #[[0],[1],[2,5],[3,5],[4,5],[2]]⟩
def link225 : StageRowLink := ⟨225, 2⟩
theorem cycleChecked225 : cycle225.check cycleTable = true := by decide +kernel
theorem linkChecked225 : link225.check rows columns.size cycle225.terms = true := by decide +kernel

def cycle226 : KLCyclicWitness := ⟨23788288396845, 21472809379611, 6666500000000, d2087, d2091, d2092, d2093, d2094, #[[45],[0,1,45],[0,2,45],[0,3,45],[0,4,45],[0,5,45],[0,6,45],[0,7,45],[0,8,45],[0,9,45],[0,10,45],[0,11,45],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[0,23,45],[0,24,45],[0,25,45],[0,26,45],[0,27,45],[0,28,45],[0,29,45],[0,30,45],[0,31,45],[0,32,45],[0,33,45],[0,45],[34],[35],[36],[37],[38],[39],[40],[41],[42],[43],[44]], #[[0,34],[1,34],[2,34],[3,34],[4,34],[5,34],[6,34],[7,34],[8,34],[9,34],[10,34],[11,34],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23,34],[24,34],[25,34],[26,34],[27,34],[28,34],[29,34],[30,34],[31,34],[32,34],[33,34],[35],[36],[37],[38],[39],[40],[41],[42],[43],[44],[45],[0]]⟩
def link226 : StageRowLink := ⟨226, 1⟩
theorem cycleChecked226 : cycle226.check cycleTable = true := by decide +kernel
theorem linkChecked226 : link226.check rows columns.size cycle226.terms = true := by decide +kernel

def cycle227 : KLCyclicWitness := ⟨16750543854496, 185193847816385, 13333000000000, d2100, d2103, d2104, d143, d135, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[22],[11,12,22],[11,13,22],[11,14,22],[11,15,22],[11,16,22],[11,17,22],[11,18,22],[11,19,22],[11,20,22],[11,21,22],[11,22]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11,22],[12,22],[13,22],[14,22],[15,22],[16,22],[17,22],[18,22],[19,22],[20,22],[21,22],[11]]⟩
def link227 : StageRowLink := ⟨227, 2⟩
theorem cycleChecked227 : cycle227.check cycleTable = true := by decide +kernel
theorem linkChecked227 : link227.check rows columns.size cycle227.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
