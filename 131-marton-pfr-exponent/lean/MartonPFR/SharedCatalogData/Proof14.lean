import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource70 : SharedSource := .rule 4 (.cyclic d12300 d12302 d12304 d12306 d12307 #[[0],[1]] #[[0],[1]])
theorem sharedChecked70 : sharedSource70.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource71 : SharedSource := .rule 2 (.cyclic d12309 d12311 d12313 d12315 d12316 #[[0],[1]] #[[0],[1]])
theorem sharedChecked71 : sharedSource71.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource72 : SharedSource := .rule 5 (.cyclic d12318 d12320 d12322 d12324 d12325 #[[0],[1]] #[[0],[1]])
theorem sharedChecked72 : sharedSource72.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource73 : SharedSource := .rule 7 (.revcond ⟨#[64,62,1], #[126,1], 128, 64, #[[0,1],[2]], [0]⟩ d12330 d12335 d12338 d12341)
theorem sharedChecked73 : sharedSource73.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource74 : SharedSource := .rule 3 (.sub ⟨#[2], #[12], #[], #[12,2], #[], #[], #[[],[0]], #[[0],[]]⟩ d11841 d12342 d11840 d12290)
theorem sharedChecked74 : sharedSource74.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
