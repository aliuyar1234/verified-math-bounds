import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source625 : OrdinarySource := .rule 28 0 (.cyclic d6150 d6152 d6154 d6155 d6156 #[[26],[0,1,26],[0,2,26],[0,3,26],[0,4,26],[0,5,26],[0,6,26],[0,7,26],[0,8,26],[0,9,26],[0,10,26],[0,11,26],[0,12,26],[0,13,26],[0,14,26],[0,15,26],[0,16,26],[0,17,26],[0,18,26],[0,19,26],[0,20,26],[0,21,26],[0,22,26],[0,23,26],[0,24,26],[0,25,26],[0,26]] #[[0,26],[1,26],[2,26],[3,26],[4,26],[5,26],[6,26],[7,26],[8,26],[9,26],[10,26],[11,26],[12,26],[13,26],[14,26],[15,26],[16,26],[17,26],[18,26],[19,26],[20,26],[21,26],[22,26],[23,26],[24,26],[25,26],[0]])
theorem checked625 : source625.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source626 : OrdinarySource := .rule 14 0 (.cyclic d6161 d6164 d6166 d6168 d4852 #[[3],[0,1,3],[0,3],[2]] #[[0,2],[1,2],[3],[0]])
theorem checked626 : source626.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source627 : OrdinarySource := .rule 14 0 (.cyclic d6173 d6176 d6178 d6180 d4862 #[[5],[1],[2],[0,5],[3],[4]] #[[0,3],[1],[2],[4],[5],[0]])
theorem checked627 : source627.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source628 : OrdinarySource := .rule 24 0 (.cyclic d6184 d6188 d6189 d6190 d6191 #[[1],[0,1]] #[[0,1],[0]])
theorem checked628 : source628.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source629 : OrdinarySource := .rule 32 0 (.cyclic d6192 d6193 d6195 d6196 d6197 #[[30],[0,1,30],[0,2,30],[0,3,30],[0,4,30],[0,5,30],[0,6,30],[0,7,30],[0,8,30],[0,9,30],[0,10,30],[0,11,30],[0,12,30],[0,13,30],[0,14,30],[0,15,30],[0,16,30],[0,17,30],[0,18,30],[0,19,30],[0,20,30],[0,21,30],[0,22,30],[0,23,30],[0,24,30],[0,25,30],[0,26,30],[0,27,30],[0,28,30],[0,29,30],[0,30]] #[[0,30],[1,30],[2,30],[3,30],[4,30],[5,30],[6,30],[7,30],[8,30],[9,30],[10,30],[11,30],[12,30],[13,30],[14,30],[15,30],[16,30],[17,30],[18,30],[19,30],[20,30],[21,30],[22,30],[23,30],[24,30],[25,30],[26,30],[27,30],[28,30],[29,30],[0]])
theorem checked629 : source629.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
