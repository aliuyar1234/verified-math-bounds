import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source225 : OrdinarySource := .rule 5 0 (.cyclic d2499 d2503 d2506 d2508 d368 #[[1],[0,1]] #[[0,1],[0]])
theorem checked225 : source225.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source226 : OrdinarySource := .rule 16 0 (.cyclic d2510 d2514 d2518 d2519 d426 #[[13],[0,1,13],[0,2,13],[0,3,13],[0,4,13],[0,5,13],[0,6,13],[0,13],[7],[8],[9],[10],[11],[12]] #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7],[8],[9],[10],[11],[12],[13],[0]])
theorem checked226 : source226.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source227 : OrdinarySource := .rule 36 0 (.cyclic d2522 d2526 d2527 d2534 d2537 #[[31],[0,1,31],[0,2,31],[0,3,31],[0,4,31],[0,5,31],[0,6,31],[0,7,31],[0,8,31],[0,9,31],[0,10,31],[0,11,31],[0,12,31],[0,13,31],[0,14,31],[0,15,31],[0,16,31],[0,17,31],[0,18,31],[0,19,31],[0,20,31],[0,21,31],[0,22,31],[0,23,31],[0,24,31],[0,25,31],[0,26,31],[0,27,31],[0,28,31],[0,29,31],[0,30,31],[0,31]] #[[0,31],[1,31],[2,31],[3,31],[4,31],[5,31],[6,31],[7,31],[8,31],[9,31],[10,31],[11,31],[12,31],[13,31],[14,31],[15,31],[16,31],[17,31],[18,31],[19,31],[20,31],[21,31],[22,31],[23,31],[24,31],[25,31],[26,31],[27,31],[28,31],[29,31],[30,31],[0]])
theorem checked227 : source227.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source228 : OrdinarySource := .rule 6 0 (.cyclic d2542 d2546 d2549 d2550 d450 #[[0],[3],[1,2,3],[1,3]] #[[0],[1,3],[2,3],[1]])
theorem checked228 : source228.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source229 : OrdinarySource := .rule 12 0 (.cyclic d2555 d2558 d2560 d2562 d452 #[[3],[0,1,3],[0,3],[2]] #[[0,2],[1,2],[3],[0]])
theorem checked229 : source229.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
