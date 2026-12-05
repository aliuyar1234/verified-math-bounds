import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source235 : OrdinarySource := .rule 6 0 (.cyclic d2660 d2663 d2666 d2667 d2668 #[[2],[0,2],[1]] #[[0,1],[2],[0]])
theorem checked235 : source235.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source236 : OrdinarySource := .rule 10 0 (.cyclic d2671 d2675 d2678 d2679 d2680 #[[7],[0,1,7],[0,2,7],[0,3,7],[0,7],[4],[5],[6]] #[[0,4],[1,4],[2,4],[3,4],[5],[6],[7],[0]])
theorem checked236 : source236.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source237 : OrdinarySource := .rule 10 0 (.cyclic d2685 d2689 d2692 d2694 d473 #[[5],[0,1,5],[0,2,5],[0,5],[3],[4]] #[[0,3],[1,3],[2,3],[4],[5],[0]])
theorem checked237 : source237.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source238 : OrdinarySource := .rule 29 0 (.cyclic d2701 d2703 d2708 d2713 d2717 #[[0],[24],[1,2,24],[1,3,24],[1,4,24],[1,5,24],[1,6,24],[1,7,24],[1,8,24],[1,9,24],[1,10,24],[1,11,24],[1,12,24],[1,13,24],[1,14,24],[1,15,24],[1,16,24],[1,17,24],[1,18,24],[1,19,24],[1,20,24],[1,21,24],[1,22,24],[1,23,24],[1,24]] #[[0],[1,24],[2,24],[3,24],[4,24],[5,24],[6,24],[7,24],[8,24],[9,24],[10,24],[11,24],[12,24],[13,24],[14,24],[15,24],[16,24],[17,24],[18,24],[19,24],[20,24],[21,24],[22,24],[23,24],[1]])
theorem checked238 : source238.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source239 : OrdinarySource := .rule 20 0 (.cyclic d2720 d2724 d2728 d2730 d2731 #[[17],[0,1,17],[0,2,17],[0,3,17],[0,4,17],[0,5,17],[0,6,17],[0,7,17],[0,8,17],[0,17],[9],[10],[11],[12],[13],[14],[15],[16]] #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9],[10],[11],[12],[13],[14],[15],[16],[17],[0]])
theorem checked239 : source239.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
