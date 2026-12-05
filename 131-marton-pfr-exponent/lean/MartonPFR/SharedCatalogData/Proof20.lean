import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource100 : SharedSource := .rule 5 (.sub ⟨#[60,2], #[48,12], #[60], #[48,12,2], #[[0]], #[[0,1]], #[[],[0],[1]], #[[0],[0],[]]⟩ d11892 d12501 d11891 d12494)
theorem sharedChecked100 : sharedSource100.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource101 : SharedSource := .rule 5 (.cyclic d12502 d12504 d12506 d12508 d12511 #[[0],[1]] #[[0],[1]])
theorem sharedChecked101 : sharedSource101.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource102 : SharedSource := .rule 4 (.sub ⟨#[29,2], #[28,3], #[31], #[28,2,1], #[[0,1]], #[[0,1]], #[[],[1],[0]], #[[0],[],[0]]⟩ d12512 d12513 d12514 d12305)
theorem sharedChecked102 : sharedSource102.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource103 : SharedSource := .rule 8 (.sub ⟨#[30], #[480], #[], #[480,30], #[], #[], #[[],[0]], #[[0],[]]⟩ d12515 d12516 d11840 d12517)
theorem sharedChecked103 : sharedSource103.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource104 : SharedSource := .rule 9 (.sub ⟨#[60,2], #[960,60], #[60], #[960,60,2], #[[0]], #[[1]], #[[],[0],[1]], #[[0],[],[]]⟩ d12518 d12519 d12520 d12521)
theorem sharedChecked104 : sharedSource104.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
