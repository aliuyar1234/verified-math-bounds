import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource110 : SharedSource := .rule 8 (.sub ⟨#[318,192,1], #[256,254,1], #[510,1], #[256,192,62,1], #[[0,1],[2]], #[[0,1],[2]], #[[],[1],[0],[2]], #[[0],[],[0],[]]⟩ d12537 d12538 d12186 d12542)
theorem sharedChecked110 : sharedSource110.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource111 : SharedSource := .rule 25 (.cond ⟨#[33554430], #[], 33554432, 0, #[], []⟩ d12543 d12544)
theorem sharedChecked111 : sharedSource111.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource112 : SharedSource := .rule 25 (.revcond ⟨#[33554430], #[], 33554432, 0, #[], []⟩ d12543 d12544 d12547 d12549)
theorem sharedChecked112 : sharedSource112.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource113 : SharedSource := .rule 13 (.revcond ⟨#[8192,126,1], #[8318,1], 8064, 8192, #[[0,1],[2]], [0]⟩ d12559 d12566 d12569 d12572)
theorem sharedChecked113 : sharedSource113.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource114 : SharedSource := .rule 7 (.revcond ⟨#[192,1], #[1], 190, 0, #[[1]], []⟩ d12577 d12579 d12581 d12584)
theorem sharedChecked114 : sharedSource114.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
