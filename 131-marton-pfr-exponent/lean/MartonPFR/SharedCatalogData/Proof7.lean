import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource35 : SharedSource := .rule 28 (.sub ⟨#[536870908], #[2], #[], #[536870908,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11941 d11942 d11840 d11943)
theorem sharedChecked35 : sharedSource35.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource36 : SharedSource := .rule 15 (.sub ⟨#[65532], #[2], #[], #[65532,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11944 d11945 d11840 d11946)
theorem sharedChecked36 : sharedSource36.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource37 : SharedSource := .rule 25 (.sub ⟨#[67108860], #[2], #[], #[67108860,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11947 d11948 d11840 d11949)
theorem sharedChecked37 : sharedSource37.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource38 : SharedSource := .rule 12 (.sub ⟨#[8188], #[2], #[], #[8188,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11950 d11951 d11840 d11952)
theorem sharedChecked38 : sharedSource38.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource39 : SharedSource := .rule 22 (.sub ⟨#[8388604], #[2], #[], #[8388604,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11953 d11954 d11840 d11955)
theorem sharedChecked39 : sharedSource39.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
