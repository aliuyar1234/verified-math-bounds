import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source770 : OrdinarySource := .rule 14 0 (.sub ⟨#[8195,4099,2051,1539,99,19,11,7], #[8195,4099,2051,1539,387,19,11,7], #[8195,4099,2051,1539,19,11,7], #[8195,4099,2051,1539,387,99,19,11,7], #[[0],[1],[2],[3],[5],[6],[7]], #[[0],[1],[2],[3],[5],[6],[7]], #[[0],[1],[2],[3],[],[4],[5],[6],[7]], #[[],[],[],[],[4],[],[],[],[]]⟩ d7306 d7307 d7308 d7309)
theorem checked770 : source770.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source771 : OrdinarySource := .inverse (.mix 1 0 d7316 d7316 d7315 d7315 d7315)
theorem checked771 : source771.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source772 : OrdinarySource := .inverse (.mix 1 0 d7324 d7324 d7323 d7323 d7323)
theorem checked772 : source772.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source773 : OrdinarySource := .inverse (.mix 1 0 d7332 d7332 d7331 d7331 d7331)
theorem checked773 : source773.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source774 : OrdinarySource := .inverse (.mix 1 0 d7338 d7338 d7335 d7335 d7335)
theorem checked774 : source774.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
