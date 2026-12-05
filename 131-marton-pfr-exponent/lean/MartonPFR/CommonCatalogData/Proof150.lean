import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source750 : OrdinarySource := .rule 14 0 (.sub ⟨#[12288,3073,513,257,129,65,33,17,9,5,3], #[8193,4097,513,257,129,65,33,17,9,5,3], #[12288,513,257,129,65,33,17,9,5,3], #[8193,4097,3073,513,257,129,65,33,17,9,5,3], #[[0],[2],[3],[4],[5],[6],[7],[8],[9],[10]], #[[0,1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], #[[],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], #[[0],[0],[],[],[],[],[],[],[],[],[],[]]⟩ d7194 d7195 d7197 d7198)
theorem checked750 : source750.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source751 : OrdinarySource := .rule 8 0 (.sub ⟨#[129,65,13,3], #[129,65,49,3], #[129,65,3], #[129,65,49,13,3], #[[0],[1],[3]], #[[0],[1],[3]], #[[0],[1],[],[2],[3]], #[[],[],[2],[],[]]⟩ d7199 d7200 d7201 d7202)
theorem checked751 : source751.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source752 : OrdinarySource := .rule 9 0 (.sub ⟨#[129,65,33,17,9,5,3], #[257,65,33,17,9,5,3], #[65,33,17,9,5,3], #[257,129,65,33,17,9,5,3], #[[1],[2],[3],[4],[5],[6]], #[[1],[2],[3],[4],[5],[6]], #[[],[0],[1],[2],[3],[4],[5],[6]], #[[0],[],[],[],[],[],[],[]]⟩ d350 d7203 d7204 d1751)
theorem checked752 : source752.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source753 : OrdinarySource := .rule 24 0 (.sub ⟨#[14680064,2097151], #[14942207,1835008], #[16777215], #[14680064,1835008,262143], #[[0,1]], #[[0,1]], #[[0],[0,1],[0]], #[[],[0],[0]]⟩ d7206 d7209 d4705 d7212)
theorem checked753 : source753.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source754 : OrdinarySource := .rule 8 0 (.sub ⟨#[153,96,5,3], #[153,80,48,3], #[153,96,3], #[153,80,48,5,3], #[[0],[1],[3]], #[[0],[1,2],[3]], #[[0],[],[1],[2],[3]], #[[],[1],[1],[],[]]⟩ d2268 d1492 d7214 d1494)
theorem checked754 : source754.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
