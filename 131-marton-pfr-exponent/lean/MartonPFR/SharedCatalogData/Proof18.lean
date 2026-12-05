import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource90 : SharedSource := .rule 11 (.sub ⟨#[1538,258,130,66,34,18,10,6,1], #[2050,258,130,66,34,18,10,6,1], #[258,130,66,34,18,10,6,1], #[2050,1538,258,130,66,34,18,10,6,1], #[[1],[2],[3],[4],[5],[6],[7],[8]], #[[1],[2],[3],[4],[5],[6],[7],[8]], #[[],[0],[1],[2],[3],[4],[5],[6],[7],[8]], #[[0],[],[],[],[],[],[],[],[],[]]⟩ d12452 d12455 d12456 d12453)
theorem sharedChecked90 : sharedSource90.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource91 : SharedSource := .rule 4 (.revcond ⟨#[10,6,1], #[6,1], 18, 0, #[[1],[2]], []⟩ d12457 d12459 d12462 d12466)
theorem sharedChecked91 : sharedSource91.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource92 : SharedSource := .rule 3 (.sub ⟨#[9,2], #[11,4], #[11], #[9,4,2], #[[0,1]], #[[0]], #[[0],[],[1]], #[[],[1],[]]⟩ d12467 d12468 d12469 d12470)
theorem sharedChecked92 : sharedSource92.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource93 : SharedSource := .rule 3 (.sub ⟨#[9,4,2], #[8,5,3], #[11,6], #[8,4,2,1], #[[0,2],[1,2]], #[[0,2],[1,2]], #[[],[1],[2],[0]], #[[0],[],[],[0]]⟩ d12470 d12471 d12472 d12473)
theorem sharedChecked93 : sharedSource93.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource94 : SharedSource := .rule 3 (.cyclic d12476 d12477 d12479 d12481 d12482 #[[0],[1]] #[[0],[1]])
theorem sharedChecked94 : sharedSource94.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
