import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source210 : KLSource := .cyclic ⟨1, 1, 1, d2665, d2669, d2670, d2677, d2680, #[[31],[0,1,31],[0,2,31],[0,3,31],[0,4,31],[0,5,31],[0,6,31],[0,7,31],[0,8,31],[0,9,31],[0,10,31],[0,11,31],[0,12,31],[0,13,31],[0,14,31],[0,15,31],[0,16,31],[0,17,31],[0,18,31],[0,19,31],[0,20,31],[0,21,31],[0,22,31],[0,23,31],[0,24,31],[0,25,31],[0,26,31],[0,27,31],[0,28,31],[0,29,31],[0,30,31],[0,31]], #[[0,31],[1,31],[2,31],[3,31],[4,31],[5,31],[6,31],[7,31],[8,31],[9,31],[10,31],[11,31],[12,31],[13,31],[14,31],[15,31],[16,31],[17,31],[18,31],[19,31],[20,31],[21,31],[22,31],[23,31],[24,31],[25,31],[26,31],[27,31],[28,31],[29,31],[30,31],[0]]⟩
theorem checked210 : source210.check meanings = true := by decide +kernel

def source211 : KLSource := .cyclic ⟨1, 1, 1, d2685, d2689, d2690, d892, d884, #[[0],[3],[1,2,3],[1,3]], #[[0],[1,3],[2,3],[1]]⟩
theorem checked211 : source211.check meanings = true := by decide +kernel

def source212 : KLSource := .cyclic ⟨1, 1, 1, d2695, d2698, d2701, d2703, d2704, #[[3],[0,1,3],[0,3],[2]], #[[0,2],[1,2],[3],[0]]⟩
theorem checked212 : source212.check meanings = true := by decide +kernel

def source213 : KLSource := .cyclic ⟨1, 1, 1, d2710, d2713, d2716, d2719, d2722, #[[0],[1],[2],[3],[4]], #[[0],[1],[2],[3],[4]]⟩
theorem checked213 : source213.check meanings = true := by decide +kernel

def source214 : KLSource := .cyclic ⟨1, 1, 1, d2726, d2730, d2731, d2039, d2732, #[[1],[0,1]], #[[0,1],[0]]⟩
theorem checked214 : source214.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
