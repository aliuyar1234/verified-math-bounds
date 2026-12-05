import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source620 : OrdinarySource := .rule 31 0 (.cyclic d6091 d6093 d6097 d6099 d6100 #[[29],[0,1,29],[0,2,29],[0,3,29],[0,4,29],[0,5,29],[0,6,29],[0,7,29],[0,8,29],[0,9,29],[0,10,29],[0,11,29],[0,12,29],[0,13,29],[0,14,29],[0,15,29],[0,16,29],[0,17,29],[0,18,29],[0,19,29],[0,20,29],[0,21,29],[0,22,29],[0,23,29],[0,24,29],[0,25,29],[0,26,29],[0,27,29],[0,28,29],[0,29]] #[[0,29],[1,29],[2,29],[3,29],[4,29],[5,29],[6,29],[7,29],[8,29],[9,29],[10,29],[11,29],[12,29],[13,29],[14,29],[15,29],[16,29],[17,29],[18,29],[19,29],[20,29],[21,29],[22,29],[23,29],[24,29],[25,29],[26,29],[27,29],[28,29],[0]])
theorem checked620 : source620.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source621 : OrdinarySource := .rule 7 0 (.cyclic d6105 d6108 d6112 d6114 d6115 #[[1],[0,1]] #[[0,1],[0]])
theorem checked621 : source621.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source622 : OrdinarySource := .rule 14 0 (.cyclic d6120 d6123 d6125 d6126 d4784 #[[7],[1],[2],[3],[0,7],[4],[5],[6]] #[[0,4],[1],[2],[3],[5],[6],[7],[0]])
theorem checked622 : source622.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source623 : OrdinarySource := .rule 18 0 (.cyclic d6129 d6130 d6132 d6133 d6134 #[[16],[0,1,16],[0,2,16],[0,3,16],[0,4,16],[0,5,16],[0,6,16],[0,7,16],[0,8,16],[0,9,16],[0,10,16],[0,11,16],[0,12,16],[0,13,16],[0,14,16],[0,15,16],[0,16]] #[[0,16],[1,16],[2,16],[3,16],[4,16],[5,16],[6,16],[7,16],[8,16],[9,16],[10,16],[11,16],[12,16],[13,16],[14,16],[15,16],[0]])
theorem checked623 : source623.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source624 : OrdinarySource := .rule 18 0 (.cyclic d6139 d6143 d6147 d6148 d6149 #[[15],[0,1,15],[0,2,15],[0,3,15],[0,4,15],[0,5,15],[0,6,15],[0,7,15],[0,15],[8],[9],[10],[11],[12],[13],[14]] #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8],[9],[10],[11],[12],[13],[14],[15],[0]])
theorem checked624 : source624.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
