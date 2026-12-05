import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource30 : SharedSource := .rule 24 (.sub ⟨#[33554428], #[2], #[], #[33554428,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11926 d11927 d11840 d11928)
theorem sharedChecked30 : sharedSource30.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource31 : SharedSource := .rule 21 (.sub ⟨#[4194300], #[2], #[], #[4194300,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11929 d11930 d11840 d11931)
theorem sharedChecked31 : sharedSource31.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource32 : SharedSource := .rule 31 (.sub ⟨#[4294967292], #[2], #[], #[4294967292,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11932 d11933 d11840 d11934)
theorem sharedChecked32 : sharedSource32.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource33 : SharedSource := .rule 8 (.sub ⟨#[508], #[2], #[], #[508,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11935 d11936 d11840 d11937)
theorem sharedChecked33 : sharedSource33.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource34 : SharedSource := .rule 18 (.sub ⟨#[524284], #[2], #[], #[524284,2], #[], #[], #[[0],[]], #[[],[0]]⟩ d11938 d11939 d11840 d11940)
theorem sharedChecked34 : sharedSource34.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
