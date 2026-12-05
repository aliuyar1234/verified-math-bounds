import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source190 : KLSource := .cyclic ⟨1, 1, 1, d2237, d2241, d2242, d728, d720, #[[1],[0,1]], #[[0,1],[0]]⟩
theorem checked190 : source190.check meanings = true := by decide +kernel

def source191 : KLSource := .cyclic ⟨1, 1, 1, d2247, d2251, d2255, d2256, d2257, #[[15],[0,1,15],[0,2,15],[0,3,15],[0,4,15],[0,5,15],[0,6,15],[0,7,15],[0,15],[8],[9],[10],[11],[12],[13],[14]], #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8],[9],[10],[11],[12],[13],[14],[15],[0]]⟩
theorem checked191 : source191.check meanings = true := by decide +kernel

def source192 : KLSource := .cyclic ⟨1, 1, 1, d2262, d2266, d2267, d752, d744, #[[0],[1],[5],[2,3,5],[2,4,5],[2,5]], #[[0],[1],[2,5],[3,5],[4,5],[2]]⟩
theorem checked192 : source192.check meanings = true := by decide +kernel

def source193 : KLSource := .cyclic ⟨1, 1, 1, d2271, d2275, d2276, d2277, d2278, #[[45],[0,1,45],[0,2,45],[0,3,45],[0,4,45],[0,5,45],[0,6,45],[0,7,45],[0,8,45],[0,9,45],[0,10,45],[0,11,45],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[0,23,45],[0,24,45],[0,25,45],[0,26,45],[0,27,45],[0,28,45],[0,29,45],[0,30,45],[0,31,45],[0,32,45],[0,33,45],[0,45],[34],[35],[36],[37],[38],[39],[40],[41],[42],[43],[44]], #[[0,34],[1,34],[2,34],[3,34],[4,34],[5,34],[6,34],[7,34],[8,34],[9,34],[10,34],[11,34],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23,34],[24,34],[25,34],[26,34],[27,34],[28,34],[29,34],[30,34],[31,34],[32,34],[33,34],[35],[36],[37],[38],[39],[40],[41],[42],[43],[44],[45],[0]]⟩
theorem checked193 : source193.check meanings = true := by decide +kernel

def source194 : KLSource := .cyclic ⟨1, 1, 1, d2282, d2286, d2287, d2288, d777, #[[3],[0,3],[1],[2]], #[[0,1],[2],[3],[0]]⟩
theorem checked194 : source194.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
