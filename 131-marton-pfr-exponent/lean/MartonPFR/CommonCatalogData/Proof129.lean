import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source645 : OrdinarySource := .rule 27 0 (.cyclic d6352 d6354 d6356 d6357 d6358 #[[25],[0,1,25],[0,2,25],[0,3,25],[0,4,25],[0,5,25],[0,6,25],[0,7,25],[0,8,25],[0,9,25],[0,10,25],[0,11,25],[0,12,25],[0,13,25],[0,14,25],[0,15,25],[0,16,25],[0,17,25],[0,18,25],[0,19,25],[0,20,25],[0,21,25],[0,22,25],[0,23,25],[0,24,25],[0,25]] #[[0,25],[1,25],[2,25],[3,25],[4,25],[5,25],[6,25],[7,25],[8,25],[9,25],[10,25],[11,25],[12,25],[13,25],[14,25],[15,25],[16,25],[17,25],[18,25],[19,25],[20,25],[21,25],[22,25],[23,25],[24,25],[0]])
theorem checked645 : source645.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source646 : OrdinarySource := .rule 33 0 (.cyclic d6368 d6369 d6379 d6385 d6391 #[[7],[0,1,7],[0,2,7],[0,3,7],[0,4,7],[0,5,7],[0,6,7],[0,7]] #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7],[0]])
theorem checked646 : source646.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source647 : OrdinarySource := .rule 13 0 (.cyclic d6396 d6400 d6404 d6406 d5009 #[[1],[0,1]] #[[0,1],[0]])
theorem checked647 : source647.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source648 : OrdinarySource := .rule 7 0 (.cyclic d6410 d6414 d6418 d6420 d6421 #[[2],[0,2],[1]] #[[0,1],[2],[0]])
theorem checked648 : source648.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source649 : OrdinarySource := .rule 7 0 (.cyclic d6424 d6427 d6430 d6432 d5024 #[[1],[0,1]] #[[0,1],[0]])
theorem checked649 : source649.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
