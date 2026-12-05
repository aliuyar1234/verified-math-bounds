import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource15 : SharedSource := .rule 9 (.revcond ⟨#[510], #[], 512, 0, #[], []⟩ d11831 d11832 d11877 d11879)
theorem sharedChecked15 : sharedSource15.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource16 : SharedSource := .rule 19 (.revcond ⟨#[524286], #[], 524288, 0, #[], []⟩ d11833 d11834 d11882 d11884)
theorem sharedChecked16 : sharedSource16.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource17 : SharedSource := .rule 13 (.revcond ⟨#[8192], #[], 8190, 0, #[], []⟩ d11835 d11836 d11887 d11889)
theorem sharedChecked17 : sharedSource17.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource18 : SharedSource := .rule 5 (.sub ⟨#[2], #[60], #[], #[60,2], #[], #[], #[[],[0]], #[[0],[]]⟩ d11890 d11891 d11840 d11892)
theorem sharedChecked18 : sharedSource18.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource19 : SharedSource := .rule 29 (.sub ⟨#[1073741820], #[2], #[], #[1073741820,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11893 d11894 d11840 d11895)
theorem sharedChecked19 : sharedSource19.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
