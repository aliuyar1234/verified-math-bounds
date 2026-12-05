import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source635 : OrdinarySource := .rule 16 0 (.cyclic d6239 d6240 d6241 d6242 d6243 #[[14],[0,1,14],[0,2,14],[0,3,14],[0,4,14],[0,5,14],[0,6,14],[0,7,14],[0,8,14],[0,9,14],[0,10,14],[0,11,14],[0,12,14],[0,13,14],[0,14]] #[[0,14],[1,14],[2,14],[3,14],[4,14],[5,14],[6,14],[7,14],[8,14],[9,14],[10,14],[11,14],[12,14],[13,14],[0]])
theorem checked635 : source635.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source636 : OrdinarySource := .rule 26 0 (.cyclic d6246 d6248 d6253 d6256 d6257 #[[24],[0,1,24],[0,2,24],[0,3,24],[0,4,24],[0,5,24],[0,6,24],[0,7,24],[0,8,24],[0,9,24],[0,10,24],[0,11,24],[0,12,24],[0,13,24],[0,14,24],[0,15,24],[0,16,24],[0,17,24],[0,18,24],[0,19,24],[0,20,24],[0,21,24],[0,22,24],[0,23,24],[0,24]] #[[0,24],[1,24],[2,24],[3,24],[4,24],[5,24],[6,24],[7,24],[8,24],[9,24],[10,24],[11,24],[12,24],[13,24],[14,24],[15,24],[16,24],[17,24],[18,24],[19,24],[20,24],[21,24],[22,24],[23,24],[0]])
theorem checked636 : source636.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source637 : OrdinarySource := .rule 9 0 (.cyclic d6260 d6264 d6268 d6270 d6271 #[[2],[0,2],[1]] #[[0,1],[2],[0]])
theorem checked637 : source637.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source638 : OrdinarySource := .rule 32 0 (.cyclic d6275 d6279 d6280 d6281 d6283 #[[5],[0,1,5],[2],[0,3,5],[0,5],[4]] #[[0,4],[1,4],[2],[3,4],[5],[0]])
theorem checked638 : source638.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source639 : OrdinarySource := .rule 12 0 (.cyclic d6284 d6288 d4965 d6289 d6292 #[[1],[0,1]] #[[0,1],[0]])
theorem checked639 : source639.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
