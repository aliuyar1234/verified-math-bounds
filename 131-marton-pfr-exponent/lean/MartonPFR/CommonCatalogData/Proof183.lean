import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source915 : OrdinarySource := .rule 24 0 (.revcond ⟨#[7340033,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 8388609, 0, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19]], []⟩ d8411 d8477 d8414 d8479)
theorem checked915 : source915.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source916 : OrdinarySource := .rule 14 0 (.sub ⟨#[4097,2049,1025,513,257,129,65,33,17,9,5,3], #[8193,6144,1025,513,257,129,65,33,17,9,5,3], #[6144,1025,513,257,129,65,33,17,9,5,3], #[8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[[0,1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]], #[[],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]], #[[0],[],[],[],[],[],[],[],[],[],[],[],[]]⟩ d8480 d8483 d8485 d743)
theorem checked916 : source916.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source917 : OrdinarySource := .rule 22 0 (.sub ⟨#[4194296,7], #[4194247,56], #[4194303], #[4194240,56,7], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d8488 d8491 d4742 d8494)
theorem checked917 : source917.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source918 : OrdinarySource := .rule 22 0 (.sub ⟨#[4194302,1], #[4194289,14], #[4194303], #[4194288,14,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d4741 d8497 d4742 d8500)
theorem checked918 : source918.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source919 : OrdinarySource := .rule 19 0 (.sub ⟨#[524286,1], #[524281,6], #[524287], #[524280,6,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d8033 d8503 d8036 d8505)
theorem checked919 : source919.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
