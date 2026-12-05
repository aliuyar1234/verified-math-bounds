import MartonPFR.SharedCatalogData.Data5
import MartonPFR.SharedCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sharedSource80 : SharedSource := .rule 3 (.cond ⟨#[12,2,1], #[14,1], 8, 0, #[[0,1],[2]], []⟩ d12352 d12358)
theorem sharedChecked80 : sharedSource80.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource81 : SharedSource := .rule 6 (.cond ⟨#[112,10,6,1], #[122,6,1], 64, 0, #[[0,1],[2],[3]], []⟩ d12365 d12372)
theorem sharedChecked81 : sharedSource81.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource82 : SharedSource := .rule 6 (.revcond ⟨#[48,14,1], #[62,1], 64, 48, #[[0,1],[2]], [0]⟩ d12377 d12380 d12383 d12386)
theorem sharedChecked82 : sharedSource82.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource83 : SharedSource := .rule 10 (.sub ⟨#[384,64,32,16,8,4,2,1], #[1538,386,66,34,18,10,6,1], #[386,66,34,18,10,6,1], #[1536,384,64,32,16,8,4,2,1], #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6],[7]], #[[1],[2],[3],[4],[5],[6],[7]], #[[6],[0],[1],[2],[3],[4],[5],[6],[7]], #[[0],[],[],[],[],[],[],[],[]]⟩ d12389 d12391 d12393 d12396)
theorem sharedChecked83 : sharedSource83.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel

def sharedSource84 : SharedSource := .rule 17 (.revcond ⟨#[65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6,1], #[66048,33280,16896,8704,4608,2560,1536,258,130,66,34,18,10,6,1], 131074, 0, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7],[8],[9],[10],[11],[12],[13],[14],[15]], []⟩ d12397 d12407 d12408 d12411)
theorem sharedChecked84 : sharedSource84.check meanings sharedMeanings = true := by rw [meanings_eq_fast,shared_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
