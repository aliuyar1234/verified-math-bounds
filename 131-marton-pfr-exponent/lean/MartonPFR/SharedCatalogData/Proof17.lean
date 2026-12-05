import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource85 : SharedSource := .rule 7 (.revcond ⟨#[94,62,1], #[96,1], 158, 62, #[[0,1],[2]], [1]⟩ d12412 d12413 d12416 d12419)
theorem sharedChecked85 : sharedSource85.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource86 : SharedSource := .rule 9 (.sub ⟨#[1020], #[2], #[], #[1020,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d12420 d12421 d11840 d11960)
theorem sharedChecked86 : sharedSource86.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource87 : SharedSource := .rule 13 (.sub ⟨#[16380], #[2], #[], #[16380,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d12422 d12423 d11840 d12030)
theorem sharedChecked87 : sharedSource87.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource88 : SharedSource := .rule 5 (.revcond ⟨#[22,14,1], #[24,1], 38, 14, #[[0,1],[2]], [1]⟩ d12424 d12426 d12429 d12432)
theorem sharedChecked88 : sharedSource88.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource89 : SharedSource := .rule 11 (.revcond ⟨#[1536,256,128,64,32,16,8,4,2,1], #[1538,258,130,66,34,18,10,6,1], 2048, 1536, #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8],[9]], [0]⟩ d12441 d12448 d12451 d12454)
theorem sharedChecked89 : sharedSource89.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
