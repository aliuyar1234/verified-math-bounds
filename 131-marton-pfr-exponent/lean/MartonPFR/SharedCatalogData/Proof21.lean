import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource105 : SharedSource := .rule 9 (.sub ⟨#[960,60,2], #[961,61,3], #[962,62], #[960,60,2,1], #[[0,2],[1,2]], #[[0,2],[1,2]], #[[0],[1],[2],[0]], #[[],[],[],[0]]⟩ d12521 d12522 d12523 d12524)
theorem sharedChecked105 : sharedSource105.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource106 : SharedSource := .rule 9 (.cyclic d12527 d12529 d12531 d12533 d12534 #[[0],[1]] #[[0],[1]])
theorem sharedChecked106 : sharedSource106.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource107 : SharedSource := .rule 6 (.sub ⟨#[124,2], #[125,3], #[126], #[124,2,1], #[[0,1]], #[[0,1]], #[[0],[1],[0]], #[[],[],[0]]⟩ d11898 d11998 d11996 d12002)
theorem sharedChecked107 : sharedSource107.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource108 : SharedSource := .rule 5 (.sub ⟨#[60,2], #[61,3], #[62], #[60,2,1], #[[0,1]], #[[0,1]], #[[0],[1],[0]], #[[],[],[0]]⟩ d11892 d12319 d12317 d12323)
theorem sharedChecked108 : sharedSource108.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource109 : SharedSource := .rule 9 (.sub ⟨#[1020,2], #[1021,3], #[1022], #[1020,2,1], #[[0,1]], #[[0,1]], #[[0],[1],[0]], #[[],[],[0]]⟩ d11960 d11962 d11959 d11966)
theorem sharedChecked109 : sharedSource109.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
