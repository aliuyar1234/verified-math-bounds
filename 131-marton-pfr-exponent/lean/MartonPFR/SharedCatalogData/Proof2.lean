import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource10 : SharedSource := .rule 3 (.revcond ⟨#[13], #[], 2, 0, #[], []⟩ d11823 d11824 d11839 d11842)
theorem sharedChecked10 : sharedSource10.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource11 : SharedSource := .rule 16 (.revcond ⟨#[2], #[], 131068, 0, #[], []⟩ d11825 d11826 d11845 d11847)
theorem sharedChecked11 : sharedSource11.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource12 : SharedSource := .rule 4 (.revcond ⟨#[2], #[], 28, 0, #[], []⟩ d11827 d11828 d11850 d11852)
theorem sharedChecked12 : sharedSource12.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource13 : SharedSource := .rule 11 (.revcond ⟨#[2046], #[], 2048, 0, #[], []⟩ d11829 d11830 d11855 d11857)
theorem sharedChecked13 : sharedSource13.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource14 : SharedSource := .rule 8 (.revcond ⟨#[390,20,12,1], #[20,12,1], 96, 390, #[[1],[2],[3]], [0]⟩ d11865 d11867 d11870 d11874)
theorem sharedChecked14 : sharedSource14.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
