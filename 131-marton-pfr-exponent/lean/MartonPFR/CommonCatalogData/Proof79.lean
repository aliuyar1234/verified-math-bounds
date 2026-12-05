import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source395 : OrdinarySource := .inverse (.mix 1 1 d4349 d4352 d4332 d4339 d4346)
theorem checked395 : source395.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source396 : OrdinarySource := .rule 4 10 (.cyclic d4353 d3131 d4355 d4356 d3101 #[[1],[0,1]] #[[0,1],[0]])
theorem checked396 : source396.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source397 : OrdinarySource := .rule 8 170 (.cyclic d4361 d4365 d4366 d3142 d3145 #[[5],[1],[0,2,5],[0,3,5],[4],[0,5]] #[[0,5],[1],[2,5],[3,5],[4],[0]])
theorem checked397 : source397.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source398 : OrdinarySource := .rule 11 682 (.cyclic d4370 d4371 d4372 d3745 d3742 #[[1],[0,1]] #[[0,1],[0]])
theorem checked398 : source398.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source399 : OrdinarySource := .rule 48 187649984473770 (.cyclic d4376 d4380 d4381 d4382 d4383 #[[45],[0,1,45],[0,2,45],[0,3,45],[0,4,45],[0,5,45],[0,6,45],[0,7,45],[0,8,45],[0,9,45],[0,10,45],[0,11,45],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[0,23,45],[0,24,45],[0,25,45],[0,26,45],[0,27,45],[0,28,45],[0,29,45],[0,30,45],[0,31,45],[0,32,45],[0,33,45],[0,45],[34],[35],[36],[37],[38],[39],[40],[41],[42],[43],[44]] #[[0,34],[1,34],[2,34],[3,34],[4,34],[5,34],[6,34],[7,34],[8,34],[9,34],[10,34],[11,34],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23,34],[24,34],[25,34],[26,34],[27,34],[28,34],[29,34],[30,34],[31,34],[32,34],[33,34],[35],[36],[37],[38],[39],[40],[41],[42],[43],[44],[45],[0]])
theorem checked399 : source399.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
