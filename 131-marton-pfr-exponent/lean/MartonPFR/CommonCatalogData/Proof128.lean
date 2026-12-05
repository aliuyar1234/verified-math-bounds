import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source640 : OrdinarySource := .rule 9 0 (.cyclic d6296 d6300 d6302 d6304 d6305 #[[1],[0,1]] #[[0,1],[0]])
theorem checked640 : source640.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source641 : OrdinarySource := .rule 30 0 (.cyclic d6308 d6310 d6312 d6316 d6317 #[[28],[0,1,28],[0,2,28],[0,3,28],[0,4,28],[0,5,28],[0,6,28],[0,7,28],[0,8,28],[0,9,28],[0,10,28],[0,11,28],[0,12,28],[0,13,28],[0,14,28],[0,15,28],[0,16,28],[0,17,28],[0,18,28],[0,19,28],[0,20,28],[0,21,28],[0,22,28],[0,23,28],[0,24,28],[0,25,28],[0,26,28],[0,27,28],[0,28]] #[[0,28],[1,28],[2,28],[3,28],[4,28],[5,28],[6,28],[7,28],[8,28],[9,28],[10,28],[11,28],[12,28],[13,28],[14,28],[15,28],[16,28],[17,28],[18,28],[19,28],[20,28],[21,28],[22,28],[23,28],[24,28],[25,28],[26,28],[27,28],[0]])
theorem checked641 : source641.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source642 : OrdinarySource := .rule 6 0 (.cyclic d6321 d6323 d6324 d6053 d4988 #[[1],[0,1]] #[[0,1],[0]])
theorem checked642 : source642.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source643 : OrdinarySource := .rule 16 0 (.cyclic d6329 d6332 d6335 d6337 d4990 #[[7],[1],[2],[3],[0,7],[4],[5],[6]] #[[0,4],[1],[2],[3],[5],[6],[7],[0]])
theorem checked643 : source643.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source644 : OrdinarySource := .rule 7 0 (.cyclic d6341 d6345 d6349 d6351 d5000 #[[3],[0,1,3],[0,3],[2]] #[[0,2],[1,2],[3],[0]])
theorem checked644 : source644.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
