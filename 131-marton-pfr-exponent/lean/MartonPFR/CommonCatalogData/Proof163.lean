import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source815 : OrdinarySource := .rule 15 0 (.sub ⟨#[16769,10240,6144,1280,768,65,33,17,9,5,3], #[16769,8448,4352,2304,1280,768,33,17,9,5,3], #[16769,10240,6144,1280,768,33,17,9,5,3], #[16769,8448,4352,2304,1280,768,65,33,17,9,5,3], #[[0],[1],[2],[3],[4],[6],[7],[8],[9],[10]], #[[0],[1,3],[2,3],[4],[5],[6],[7],[8],[9],[10]], #[[0],[],[1,2],[1],[3],[4],[5],[6],[7],[8],[9],[10]], #[[],[1],[1],[1],[],[],[],[],[],[],[],[]]⟩ d7695 d7696 d7698 d7699)
theorem checked815 : source815.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source816 : OrdinarySource := .rule 24 0 (.sub ⟨#[16777200,15], #[16776975,240], #[16777215], #[16776960,240,15], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d5587 d7702 d4705 d7705)
theorem checked816 : source816.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source817 : OrdinarySource := .rule 32 0 (.sub ⟨#[3221225472,1073741823], #[3489660927,805306368], #[4294967295], #[3221225472,805306368,268435455], #[[0,1]], #[[0,1]], #[[0],[0,1],[0]], #[[],[0],[0]]⟩ d7708 d7711 d1596 d7714)
theorem checked817 : source817.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source818 : OrdinarySource := .rule 16 0 (.sub ⟨#[33153,8448,4352,2304,1280,768,65,33,17,9,5,3], #[33153,16640,8448,4352,2304,1280,768,33,17,9,5,3], #[33153,8448,4352,2304,1280,768,33,17,9,5,3], #[33153,16640,8448,4352,2304,1280,768,65,33,17,9,5,3], #[[0],[1],[2],[3],[4],[5],[7],[8],[9],[10],[11]], #[[0],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]], #[[0],[],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]], #[[],[1],[],[],[],[],[],[],[],[],[],[],[]]⟩ d7715 d7716 d7717 d7718)
theorem checked818 : source818.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source819 : OrdinarySource := .rule 12 0 (.sub ⟨#[512,256,128,96,16,8,4,3], #[3075,515,259,131,99,19,11,7], #[515,259,131,99,19,11,7], #[3072,512,256,128,96,16,8,4,3], #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], #[[1],[2],[3],[4],[5],[6],[7]], #[[7],[0],[1],[2],[3],[4],[5],[6],[7]], #[[0],[],[],[],[],[],[],[],[]]⟩ d7722 d7723 d7724 d5688)
theorem checked819 : source819.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
