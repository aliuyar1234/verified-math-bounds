import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source575 : OrdinarySource := .rule 12 0 (.sub ⟨#[2145,1536,320,192,17,9,5,3], #[2145,1088,576,320,192,24,5,3], #[2145,1536,320,192,24,5,3], #[2145,1088,576,320,192,17,9,5,3], #[[0],[1],[2],[3],[4,5],[6],[7]], #[[0],[1,2],[3],[4],[5],[6],[7]], #[[0],[],[1],[2],[3],[4],[5],[6],[7]], #[[],[1],[1],[],[],[],[],[],[]]⟩ d5628 d5631 d5634 d5635)
theorem checked575 : source575.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source576 : OrdinarySource := .rule 8 0 (.sub ⟨#[254,1], #[253,2], #[255], #[252,2,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d5636 d5638 d1277 d5639)
theorem checked576 : source576.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source577 : OrdinarySource := .rule 18 0 (.sub ⟨#[262142,1], #[262141,2], #[262143], #[262140,2,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d5641 d5643 d5644 d5646)
theorem checked577 : source577.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source578 : OrdinarySource := .rule 9 0 (.sub ⟨#[263,135,103], #[280,152,120], #[352,224], #[263,135,103,31], #[[0,2],[1,2]], #[[0,2],[1,2]], #[[0],[1],[2],[0]], #[[],[],[],[0]]⟩ d5647 d5648 d5649 d5650)
theorem checked578 : source578.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source579 : OrdinarySource := .rule 12 0 (.sub ⟨#[3073,513,57,7], #[3073,513,449,7], #[3073,513,7], #[3073,513,449,57,7], #[[0],[1],[3]], #[[0],[1],[3]], #[[0],[1],[],[2],[3]], #[[],[],[2],[],[]]⟩ d5651 d5652 d5653 d5654)
theorem checked579 : source579.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
