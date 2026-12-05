import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource65 : SharedSource := .rule 25 (.cyclic d12242 d12244 d12246 d12250 d12254 #[[0],[1]] #[[0],[1]])
theorem sharedChecked65 : sharedSource65.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource66 : SharedSource := .rule 12 (.cyclic d12256 d12258 d12260 d12262 d12265 #[[0],[1]] #[[0],[1]])
theorem sharedChecked66 : sharedSource66.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource67 : SharedSource := .rule 22 (.cyclic d12267 d12269 d12271 d12273 d12277 #[[0],[1]] #[[0],[1]])
theorem sharedChecked67 : sharedSource67.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource68 : SharedSource := .rule 32 (.cyclic d12278 d12280 d12282 d12284 d12288 #[[0],[1]] #[[0],[1]])
theorem sharedChecked68 : sharedSource68.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource69 : SharedSource := .rule 3 (.cyclic d12291 d12293 d12295 d12297 d12298 #[[0],[1]] #[[0],[1]])
theorem sharedChecked69 : sharedSource69.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
