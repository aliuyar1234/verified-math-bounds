import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source425 : OrdinarySource := .rule 16 0 (.bridge ⟨#[32770,4098,2050,1026,514,258,130,66,34,18,10,6], #[32776,1032,72,40], #[4098,2050,1026,514,258,130,66,34,18,10,6], 9, 3, #[[0,10],[3,10],[7,10],[8,10]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]], [10]⟩ d4634 d4635 d4638 d4641)
theorem checked425 : source425.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source426 : OrdinarySource := .rule 12 0 (.bridge ⟨#[3904,191], #[4095], #[], 63, 128, #[[0,1]], #[], [1]⟩ d4251 d4642 d4250 d4648)
theorem checked426 : source426.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source427 : OrdinarySource := .rule 16 0 (.bridge ⟨#[61455,3855,208,47], #[61455,3855,255], #[], 15, 32, #[[0],[1],[2,3]], #[], [3]⟩ d4149 d965 d4148 d4655)
theorem checked427 : source427.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source428 : OrdinarySource := .rule 10 0 (.bridge ⟨#[768,192,48,8,4,2], #[770,194,50,10,6], #[], 3, 1, #[[0,5],[1,5],[2,5],[3,5],[4,5]], #[], [5]⟩ d4656 d56 d4659 d4665)
theorem checked428 : source428.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source429 : OrdinarySource := .rule 13 0 (.sub ⟨#[4097,2049,1025,1021], #[4096,2048,1024,1], #[4097,2049,1025], #[4096,2048,1024,1020,1], #[[0],[1],[2]], #[[0,3],[1,3],[2,3]], #[[],[0,1],[0,2],[0,3],[0]], #[[0],[0],[0],[0],[0]]⟩ d4666 d4667 d4668 d4672)
theorem checked429 : source429.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
