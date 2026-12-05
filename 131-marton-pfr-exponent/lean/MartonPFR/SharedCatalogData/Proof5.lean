import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource25 : SharedSource := .rule 30 (.sub ⟨#[2147483644], #[2], #[], #[2147483644,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11911 d11912 d11840 d11913)
theorem sharedChecked25 : sharedSource25.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource26 : SharedSource := .rule 7 (.sub ⟨#[252], #[2], #[], #[252,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11914 d11915 d11840 d11916)
theorem sharedChecked26 : sharedSource26.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource27 : SharedSource := .rule 17 (.sub ⟨#[262140], #[2], #[], #[262140,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11917 d11918 d11840 d11919)
theorem sharedChecked27 : sharedSource27.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource28 : SharedSource := .rule 27 (.sub ⟨#[268435452], #[2], #[], #[268435452,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11920 d11921 d11840 d11922)
theorem sharedChecked28 : sharedSource28.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource29 : SharedSource := .rule 14 (.sub ⟨#[32764], #[2], #[], #[32764,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11923 d11924 d11840 d11925)
theorem sharedChecked29 : sharedSource29.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
