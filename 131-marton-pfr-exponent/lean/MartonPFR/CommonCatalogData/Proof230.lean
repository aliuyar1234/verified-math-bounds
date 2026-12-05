import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1150 : OrdinarySource := .rule 11 0 (.revcond ⟨#[1984,56,6,1], #[1984,57,7], 192, 1, #[[0],[1,3],[2,3]], [3]⟩ d10142 d10143 d10139 d10147)
theorem checked1150 : source1150.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1151 : OrdinarySource := .rule 8 0 (.revcond ⟨#[144,80,48,14], #[158,94,62], 31, 0, #[[0,3],[1,3],[2,3]], []⟩ d10154 d5356 d10151 d5359)
theorem checked1151 : source1151.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1152 : OrdinarySource := .rule 14 0 (.revcond ⟨#[16380,3], #[16383], 60, 16380, #[[0,1]], [0]⟩ d10164 d10170 d10160 d10167)
theorem checked1152 : source1152.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1153 : OrdinarySource := .rule 5 0 (.revcond ⟨#[18,10,6], #[24,6], 3, 0, #[[0,1],[2]], []⟩ d666 d10175 d669 d10172)
theorem checked1153 : source1153.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1154 : OrdinarySource := .rule 15 0 (.revcond ⟨#[24576,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[24576,2049,1025,513,257,129,65,33,17,9,5,3], 8193, 0, #[[0],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12]], []⟩ d10093 d10176 d10178 d10182)
theorem checked1154 : source1154.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
