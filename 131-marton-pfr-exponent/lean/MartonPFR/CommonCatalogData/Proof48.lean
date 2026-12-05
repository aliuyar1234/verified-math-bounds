import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source240 : OrdinarySource := .rule 30 0 (.cyclic d2735 d2739 d2747 d2755 d2758 #[[26],[0,1,26],[0,2,26],[0,3,26],[0,4,26],[0,5,26],[0,6,26],[0,7,26],[0,8,26],[0,9,26],[0,10,26],[0,11,26],[0,12,26],[0,13,26],[0,14,26],[0,15,26],[0,16,26],[0,17,26],[0,18,26],[0,19,26],[0,20,26],[0,21,26],[0,22,26],[0,23,26],[0,24,26],[0,25,26],[0,26]] #[[0,26],[1,26],[2,26],[3,26],[4,26],[5,26],[6,26],[7,26],[8,26],[9,26],[10,26],[11,26],[12,26],[13,26],[14,26],[15,26],[16,26],[17,26],[18,26],[19,26],[20,26],[21,26],[22,26],[23,26],[24,26],[25,26],[0]])
theorem checked240 : source240.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source241 : OrdinarySource := .rule 30 0 (.cyclic d2762 d2766 d2773 d2779 d2782 #[[27],[0,1,27],[0,2,27],[0,3,27],[0,4,27],[0,5,27],[0,6,27],[0,7,27],[0,8,27],[0,9,27],[0,10,27],[0,11,27],[0,12,27],[0,13,27],[0,14,27],[0,15,27],[0,16,27],[0,17,27],[0,18,27],[0,19,27],[0,20,27],[0,21,27],[0,22,27],[0,23,27],[0,24,27],[0,25,27],[0,26,27],[0,27]] #[[0,27],[1,27],[2,27],[3,27],[4,27],[5,27],[6,27],[7,27],[8,27],[9,27],[10,27],[11,27],[12,27],[13,27],[14,27],[15,27],[16,27],[17,27],[18,27],[19,27],[20,27],[21,27],[22,27],[23,27],[24,27],[25,27],[26,27],[0]])
theorem checked241 : source241.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source242 : OrdinarySource := .rule 6 0 (.cyclic d2787 d2791 d2794 d2796 d487 #[[2],[0,2],[1]] #[[0,1],[2],[0]])
theorem checked242 : source242.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source243 : OrdinarySource := .rule 6 0 (.cyclic d2800 d2804 d2807 d2809 d489 #[[1],[0,1]] #[[0,1],[0]])
theorem checked243 : source243.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source244 : OrdinarySource := .rule 16 0 (.cyclic d2813 d2817 d2818 d2820 d2821 #[[1],[0,1]] #[[0,1],[0]])
theorem checked244 : source244.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
