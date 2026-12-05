import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source220 : KLSource := .cyclic ⟨1, 1, 1, d2907, d2911, d2912, d2913, d1571, #[[17],[0,1,17],[0,2,17],[0,3,17],[0,4,17],[0,5,17],[0,6,17],[0,7,17],[0,8,17],[0,17],[9],[10],[11],[12],[13],[14],[15],[16]], #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9],[10],[11],[12],[13],[14],[15],[16],[17],[0]]⟩
theorem checked220 : source220.check meanings = true := by decide +kernel

def source221 : KLSource := .cyclic ⟨1, 1, 1, d2918, d2922, d2923, d1586, d1580, #[[2],[0,2],[1]], #[[0,1],[2],[0]]⟩
theorem checked221 : source221.check meanings = true := by decide +kernel

def source222 : KLSource := .cyclic ⟨1, 1, 1, d2927, d2930, d2931, d930, d923, #[[1],[0,1]], #[[0,1],[0]]⟩
theorem checked222 : source222.check meanings = true := by decide +kernel

def source223 : KLSource := .cyclic ⟨1, 1, 1, d2935, d2939, d420, d2941, d2942, #[[1],[0,1]], #[[0,1],[0]]⟩
theorem checked223 : source223.check meanings = true := by decide +kernel

def source224 : KLSource := .cyclic ⟨1, 1, 1, d2946, d2948, d2980, d2986, d503, #[[15],[0,1,15],[0,2,15],[0,3,15],[0,4,15],[0,5,15],[0,6,15],[0,7,15],[0,8,15],[0,9,15],[0,10,15],[0,11,15],[0,12,15],[0,13,15],[0,14,15],[0,15]], #[[0,15],[1,15],[2,15],[3,15],[4,15],[5,15],[6,15],[7,15],[8,15],[9,15],[10,15],[11,15],[12,15],[13,15],[14,15],[0]]⟩
theorem checked224 : source224.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
