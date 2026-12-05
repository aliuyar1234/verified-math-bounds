import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource20 : SharedSource := .rule 6 (.sub ⟨#[124], #[2], #[], #[124,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11896 d11897 d11840 d11898)
theorem sharedChecked20 : sharedSource20.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource21 : SharedSource := .rule 26 (.sub ⟨#[134217724], #[2], #[], #[134217724,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11899 d11900 d11840 d11901)
theorem sharedChecked21 : sharedSource21.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource22 : SharedSource := .rule 23 (.sub ⟨#[16777212], #[2], #[], #[16777212,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11902 d11903 d11840 d11904)
theorem sharedChecked22 : sharedSource22.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource23 : SharedSource := .rule 10 (.sub ⟨#[2044], #[2], #[], #[2044,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11905 d11906 d11840 d11907)
theorem sharedChecked23 : sharedSource23.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource24 : SharedSource := .rule 20 (.sub ⟨#[2097148], #[2], #[], #[2097148,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11908 d11909 d11840 d11910)
theorem sharedChecked24 : sharedSource24.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
