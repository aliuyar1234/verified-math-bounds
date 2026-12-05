import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource5 : SharedSource := .rule 4 (.cond ⟨#[2], #[], 28, 0, #[], []⟩ d11827 d11828)
theorem sharedChecked5 : sharedSource5.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource6 : SharedSource := .rule 11 (.cond ⟨#[2046], #[], 2048, 0, #[], []⟩ d11829 d11830)
theorem sharedChecked6 : sharedSource6.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource7 : SharedSource := .rule 9 (.cond ⟨#[510], #[], 512, 0, #[], []⟩ d11831 d11832)
theorem sharedChecked7 : sharedSource7.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource8 : SharedSource := .rule 19 (.cond ⟨#[524286], #[], 524288, 0, #[], []⟩ d11833 d11834)
theorem sharedChecked8 : sharedSource8.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource9 : SharedSource := .rule 13 (.cond ⟨#[8192], #[], 8190, 0, #[], []⟩ d11835 d11836)
theorem sharedChecked9 : sharedSource9.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
