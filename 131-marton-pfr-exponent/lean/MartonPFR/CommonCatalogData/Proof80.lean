import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source400 : OrdinarySource := .rule 31 715827882 (.cyclic d4387 d4391 d4392 d3590 d3589 #[[1],[0,1]] #[[0,1],[0]])
theorem checked400 : source400.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source401 : OrdinarySource := .rule 15 10922 (.cyclic d4398 d4401 d4403 d4405 d4406 #[[10],[0,1,10],[0,2,10],[0,3,10],[0,4,10],[0,10],[5],[6],[7],[8],[9]] #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8],[9],[10],[0]])
theorem checked401 : source401.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source402 : OrdinarySource := .rule 15 10922 (.cyclic d4412 d4415 d4416 d4417 d4418 #[[9],[0,1,9],[0,2,9],[0,3,9],[0,4,9],[5],[0,9],[6],[7],[8]] #[[0,6],[1,6],[2,6],[3,6],[4,6],[5],[7],[8],[9],[0]])
theorem checked402 : source402.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source403 : OrdinarySource := .rule 5 10 (.cyclic d4422 d4426 d4429 d4431 d4434 #[[1],[0,1]] #[[0,1],[0]])
theorem checked403 : source403.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source404 : OrdinarySource := .rule 12 2730 (.cyclic d4439 d4443 d4446 d4447 d3225 #[[0],[1],[9],[2,3,9],[2,4,9],[2,5,9],[6],[2,7,9],[2,9],[8]] #[[0],[1],[2,8],[3,8],[4,8],[5,8],[6],[7,8],[9],[2]])
theorem checked404 : source404.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
