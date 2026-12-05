import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source755 : OrdinarySource := .rule 12 0 (.sub ⟨#[1537,385,65,33,17,9,5,3], #[2049,385,65,33,17,9,5,3], #[385,65,33,17,9,5,3], #[2049,1537,385,65,33,17,9,5,3], #[[1],[2],[3],[4],[5],[6],[7]], #[[1],[2],[3],[4],[5],[6],[7]], #[[],[0],[1],[2],[3],[4],[5],[6],[7]], #[[0],[],[],[],[],[],[],[],[]]⟩ d7215 d7216 d7217 d7218)
theorem checked755 : source755.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source756 : OrdinarySource := .rule 14 0 (.sub ⟨#[16382,1], #[16381,2], #[16383], #[16380,2,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d7220 d7222 d137 d7224)
theorem checked756 : source756.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source757 : OrdinarySource := .rule 16 0 (.sub ⟨#[16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[32769,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13]], #[[],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13]], #[[0],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩ d4680 d7225 d7226 d413)
theorem checked757 : source757.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source758 : OrdinarySource := .rule 13 0 (.sub ⟨#[2049,1537,257,129,65,33,17,9,5,3], #[4097,1537,257,129,65,33,17,9,5,3], #[1537,257,129,65,33,17,9,5,3], #[4097,2049,1537,257,129,65,33,17,9,5,3], #[[1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[0],[],[],[],[],[],[],[],[],[],[]]⟩ d7227 d7228 d7229 d7230)
theorem checked758 : source758.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source759 : OrdinarySource := .rule 9 0 (.sub ⟨#[259,195,63], #[304,240,12], #[316,252], #[259,195,51,12], #[[0,2],[1,2]], #[[0,2],[1,2]], #[[0],[1],[0],[0,2]], #[[],[],[0],[0]]⟩ d7231 d7234 d7235 d7237)
theorem checked759 : source759.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
