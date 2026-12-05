import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source205 : KLSource := .cyclic ⟨1, 1, 1, d2536, d2538, d2540, d2542, d511, #[[0]], #[[0]]⟩
theorem checked205 : source205.check meanings = true := by decide +kernel

def source206 : KLSource := .cyclic ⟨1, 1, 1, d2547, d2551, d2555, d2557, d2558, #[[0],[1],[5],[2,3,5],[2,4,5],[2,5]], #[[0],[1],[2,5],[3,5],[4,5],[2]]⟩
theorem checked206 : source206.check meanings = true := by decide +kernel

def source207 : KLSource := .cyclic ⟨1, 1, 1, d2563, d2567, d2571, d2573, d2574, #[[1],[0,1]], #[[0,1],[0]]⟩
theorem checked207 : source207.check meanings = true := by decide +kernel

def source208 : KLSource := .cyclic ⟨1, 1, 1, d2577, d2581, d2582, d1541, d1537, #[[13],[0,1,13],[0,2,13],[0,3,13],[0,4,13],[0,5,13],[0,6,13],[0,13],[7],[8],[9],[10],[11],[12]], #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7],[8],[9],[10],[11],[12],[13],[0]]⟩
theorem checked208 : source208.check meanings = true := by decide +kernel

def source209 : KLSource := .cyclic ⟨1, 1, 1, d2586, d2590, d2639, d2658, d2661, #[[24],[0,1,24],[0,2,24],[0,3,24],[0,4,24],[0,5,24],[0,6,24],[0,7,24],[0,8,24],[0,9,24],[0,10,24],[0,11,24],[0,12,24],[0,13,24],[0,14,24],[0,15,24],[0,16,24],[0,17,24],[0,18,24],[0,19,24],[0,20,24],[0,21,24],[0,22,24],[0,23,24],[0,24]], #[[0,24],[1,24],[2,24],[3,24],[4,24],[5,24],[6,24],[7,24],[8,24],[9,24],[10,24],[11,24],[12,24],[13,24],[14,24],[15,24],[16,24],[17,24],[18,24],[19,24],[20,24],[21,24],[22,24],[23,24],[0]]⟩
theorem checked209 : source209.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
