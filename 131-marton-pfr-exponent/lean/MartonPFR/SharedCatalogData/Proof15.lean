import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource75 : SharedSource := .rule 4 (.sub ⟨#[2], #[28], #[], #[28,2], #[], #[], #[[],[0]], #[[0],[]]⟩ d11848 d11851 d11840 d11849)
theorem sharedChecked75 : sharedSource75.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource76 : SharedSource := .rule 2 (.sub ⟨#[2], #[4], #[], #[4,2], #[], #[], #[[],[0]], #[[0],[]]⟩ d12343 d12344 d11840 d11821)
theorem sharedChecked76 : sharedSource76.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource77 : SharedSource := .rule 19 (.sub ⟨#[1048572], #[2], #[], #[1048572,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d12345 d12346 d11840 d11972)
theorem sharedChecked77 : sharedSource77.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource78 : SharedSource := .rule 16 (.sub ⟨#[131068], #[2], #[], #[131068,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11846 d11843 d11840 d11844)
theorem sharedChecked78 : sharedSource78.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource79 : SharedSource := .rule 11 (.sub ⟨#[4092], #[2], #[], #[4092,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d12347 d12348 d11840 d12149)
theorem sharedChecked79 : sharedSource79.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
