import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource95 : SharedSource := .rule 3 (.add (.add (.add (.sub ⟨#[2], #[4], #[], #[4,2], #[], #[], #[[],[0]], #[[0],[]]⟩ d11841 d12483 d11840 d12484) (.sub ⟨#[4,2], #[8], #[], #[8,4,2], #[], #[], #[[],[0],[1]], #[[0],[],[]]⟩ d12484 d12485 d11840 d12486)) (.add (.sub ⟨#[3], #[5], #[], #[5,3], #[], #[], #[[],[0]], #[[0],[]]⟩ d12487 d12488 d11840 d12489) (.sub ⟨#[5,3], #[9], #[], #[9,5,3], #[], #[], #[[],[0],[1]], #[[0],[],[]]⟩ d12489 d12490 d11840 d12491))) (.sub ⟨#[8,4,2], #[9,5,3], #[10,6], #[8,4,2,1], #[[0,2],[1,2]], #[[0,2],[1,2]], #[[0],[1],[2],[0]], #[[],[],[],[0]]⟩ d12486 d12491 d12475 d12473))
theorem sharedChecked95 : sharedSource95.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource96 : SharedSource := .rule 2 (.add (.add (.sub ⟨#[2], #[4], #[], #[4,2], #[], #[], #[[],[0]], #[[0],[]]⟩ d12343 d12344 d11840 d11821) (.sub ⟨#[3], #[5], #[], #[5,3], #[], #[], #[[],[0]], #[[0],[]]⟩ d12492 d12493 d11840 d12310)) (.sub ⟨#[4,2], #[5,3], #[6], #[4,2,1], #[[0,1]], #[[0,1]], #[[0],[1],[0]], #[[],[],[0]]⟩ d11821 d12310 d12308 d12314))
theorem sharedChecked96 : sharedSource96.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource97 : SharedSource := .rule 3 (.sub ⟨#[12,2], #[13,3], #[14], #[12,2,1], #[[0,1]], #[[0,1]], #[[0],[1],[0]], #[[],[],[0]]⟩ d12290 d12292 d12289 d12296)
theorem sharedChecked97 : sharedSource97.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource98 : SharedSource := .rule 5 (.sub ⟨#[48,12,2], #[49,13,3], #[50,14], #[48,12,2,1], #[[0,2],[1,2]], #[[0,2],[1,2]], #[[0],[1],[2],[0]], #[[],[],[],[0]]⟩ d12494 d12495 d12496 d12497)
theorem sharedChecked98 : sharedSource98.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource99 : SharedSource := .rule 4 (.sub ⟨#[6], #[24], #[], #[24,6], #[], #[], #[[],[0]], #[[0],[]]⟩ d12498 d12499 d11840 d12500)
theorem sharedChecked99 : sharedSource99.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
