import MartonPFR.KLSemantics.Klstep9.CycleData

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def cycle234 : KLCyclicWitness := ⟨7025102582201, 15517739373650, 3333250000000, d2229, d2233, d2234, d1797, d1788, #[[7],[0,1,7],[0,2,7],[0,3,7],[0,7],[4],[5],[6]], #[[0,4],[1,4],[2,4],[3,4],[5],[6],[7],[0]]⟩
def link234 : StageRowLink := ⟨234, 1⟩
theorem cycleChecked234 : cycle234.check cycleTable = true := by decide +kernel
theorem linkChecked234 : link234.check rows columns.size cycle234.terms = true := by decide +kernel

def cycle235 : KLCyclicWitness := ⟨15622662308718, 269858015076413, 13333000000000, d2239, d2243, d2305, d2337, d2340, #[[30],[0,1,30],[0,2,30],[0,3,30],[0,4,30],[0,5,30],[0,6,30],[0,7,30],[0,8,30],[0,9,30],[0,10,30],[0,11,30],[0,12,30],[0,13,30],[0,14,30],[0,15,30],[0,16,30],[0,17,30],[0,18,30],[0,19,30],[0,20,30],[0,21,30],[0,22,30],[0,23,30],[0,24,30],[0,25,30],[0,26,30],[0,27,30],[0,28,30],[0,29,30],[0,30]], #[[0,30],[1,30],[2,30],[3,30],[4,30],[5,30],[6,30],[7,30],[8,30],[9,30],[10,30],[11,30],[12,30],[13,30],[14,30],[15,30],[16,30],[17,30],[18,30],[19,30],[20,30],[21,30],[22,30],[23,30],[24,30],[25,30],[26,30],[27,30],[28,30],[29,30],[0]]⟩
def link235 : StageRowLink := ⟨235, 2⟩
theorem cycleChecked235 : cycle235.check cycleTable = true := by decide +kernel
theorem linkChecked235 : link235.check rows columns.size cycle235.terms = true := by decide +kernel

def cycle236 : KLCyclicWitness := ⟨17887466802152, 142779911495033, 13333000000000, d2345, d2349, d2353, d2354, d2357, #[[29],[0,1,29],[0,2,29],[0,3,29],[0,4,29],[0,5,29],[0,6,29],[0,7,29],[0,8,29],[0,9,29],[0,10,29],[0,11,29],[0,12,29],[0,13,29],[0,14,29],[0,29],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28]], #[[0,15],[1,15],[2,15],[3,15],[4,15],[5,15],[6,15],[7,15],[8,15],[9,15],[10,15],[11,15],[12,15],[13,15],[14,15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28],[29],[0]]⟩
def link236 : StageRowLink := ⟨236, 2⟩
theorem cycleChecked236 : cycle236.check cycleTable = true := by decide +kernel
theorem linkChecked236 : link236.check rows columns.size cycle236.terms = true := by decide +kernel

def cycle237 : KLCyclicWitness := ⟨52441691134317, 41441678905244, 13333000000000, d2361, d2364, d2367, d2369, d2370, #[[1],[0,1]], #[[0,1],[0]]⟩
def link237 : StageRowLink := ⟨237, 1⟩
theorem cycleChecked237 : cycle237.check cycleTable = true := by decide +kernel
theorem linkChecked237 : link237.check rows columns.size cycle237.terms = true := by decide +kernel

def cycle238 : KLCyclicWitness := ⟨75582265769191, 38741686935576, 13333000000000, d2372, d2373, d2375, d2377, d1008, #[[0]], #[[0]]⟩
def link238 : StageRowLink := ⟨238, 1⟩
theorem cycleChecked238 : cycle238.check cycleTable = true := by decide +kernel
theorem linkChecked238 : link238.check rows columns.size cycle238.terms = true := by decide +kernel

def cycle239 : KLCyclicWitness := ⟨32155879133117, 55212600766503, 13333000000000, d2382, d2386, d2390, d2392, d2393, #[[0],[1],[5],[2,3,5],[2,4,5],[2,5]], #[[0],[1],[2,5],[3,5],[4,5],[2]]⟩
def link239 : StageRowLink := ⟨239, 1⟩
theorem cycleChecked239 : cycle239.check cycleTable = true := by decide +kernel
theorem linkChecked239 : link239.check rows columns.size cycle239.terms = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
